# -*- coding: utf-8 -*-
"""
闲鱼（goofish.com）搜索结果采集工具（GUI 版）
基于 DrissionPage 接管浏览器 + tkinter 界面。

功能：
- 采集商品标题、价格、成色、品牌、规格、想要人数、卖家地区、卖家标签、链接
- 自动翻页、去重，导出到 Excel
- 可配置延时（单个秒数或 "min-max" 区间随机延时），降低被风控概率

使用方法：
1. 点击“打开浏览器并登录”，在弹出的浏览器中手动登录闲鱼。
2. 填写关键词、页数、延时，点击“开始采集”。
"""
import queue
import random
import re
import threading
import time
import tkinter as tk
from datetime import datetime
from tkinter import messagebox, scrolledtext
from urllib.parse import quote

import pandas as pd
from DrissionPage import ChromiumPage


# ==================== 配色与字体 ====================
C_BG = '#eef1f6'          # 窗口背景
C_CARD = '#ffffff'        # 卡片背景
C_PRIMARY = '#2f6bff'     # 主色（开始采集）
C_PRIMARY_H = '#1e56e0'   # 主色悬停
C_GREEN = '#18a058'       # 打开浏览器
C_GREEN_H = '#0e8a49'
C_RED = '#e5484d'         # 停止
C_RED_H = '#c8363a'
C_TEXT = '#2b3440'        # 主文字
C_MUTED = '#8a94a6'       # 次要文字
C_BORDER = '#e3e8ef'      # 边框
C_DISABLED = '#c6ceda'    # 禁用按钮
C_LOG_BG = '#202832'      # 日志背景
C_LOG_FG = '#c9d4e3'      # 日志文字

FONT_UI = ('Microsoft YaHei UI', 10)
FONT_TITLE = ('Microsoft YaHei UI', 16, 'bold')
FONT_SUB = ('Microsoft YaHei UI', 9)
FONT_LABEL = ('Microsoft YaHei UI', 10)
FONT_BTN = ('Microsoft YaHei UI', 10, 'bold')
FONT_MONO = ('Consolas', 10)


# ==================== 工具函数 ====================
def parse_delay(text, default=None):
    """解析延时：支持单个数字（秒），也支持 'min-max' 区间随机（秒）。"""
    text = (text or '').strip()
    if not text:
        return default
    try:
        if '-' in text:
            parts = text.split('-')
            lo, hi = float(parts[0].strip()), float(parts[1].strip())
            if hi < lo:
                lo, hi = hi, lo
            return random.uniform(lo, hi)
        return float(text)
    except (ValueError, IndexError):
        return default


def parse_number(text):
    """从文本中提取数字（支持千分位和小数）"""
    if not text:
        return None
    m = re.search(r'-?\d[\d,]*(?:\.\d+)?', str(text))
    if not m:
        return None
    return float(m.group().replace(',', ''))


# 一次性在浏览器内提取整页数据：单个 JS 往返，避免逐元素查询造成的卡顿
_JS_EXTRACT = r"""
(function () {
  function one(root, sel) {
    var e = root.querySelector(sel);
    return e ? (e.textContent || '').replace(/\s+/g, ' ').trim() : '';
  }
  var cards = document.querySelectorAll('a[class*="feeds-item-wrap"]');
  var out = [];
  for (var i = 0; i < cards.length; i++) {
    var c = cards[i];
    var title = '';
    var td = c.querySelector('[class*="row1-wrap-title"]');
    if (td) title = td.getAttribute('title') || '';
    if (!title) title = one(c, '[class*="main-title"]');
    var cpvs = [];
    c.querySelectorAll('span[class*="cpv--"]').forEach(function (e) {
      var t = (e.textContent || '').trim();
      if (t) cpvs.push(t);
    });
    out.push({
      title: title,
      price: one(c, '[class*="price-wrap"]'),
      want: one(c, '[class*="price-desc"]'),
      cpvs: cpvs,
      seller: one(c, 'p[class*="seller-text--"]'),
      tag: one(c, '[class*="gradient-image-text"]'),
      link: c.getAttribute('href') || ''
    });
  }
  return out;
})()
"""


def parse_page(page, keyword):
    """解析当前页面所有商品卡片（一次性 JS 提取，速度快）"""
    now = datetime.now().strftime('%Y-%m-%d %H:%M:%S')
    raw = page.run_js(_JS_EXTRACT, as_expr=True) or []
    items = []
    for r in raw:
        price_text = (r.get('price') or '').strip()
        want_text = (r.get('want') or '').strip()
        cpv = [x for x in (r.get('cpvs') or []) if x]
        item = {
            '标题': (r.get('title') or '').strip(),
            '价格': price_text,
            '价格数值': parse_number(price_text),
            '成色': cpv[0] if len(cpv) > 0 else '',
            '品牌': cpv[1] if len(cpv) > 1 else '',
            '规格': ' | '.join(cpv[2:]) if len(cpv) > 2 else '',
            '属性': ' | '.join(cpv),
            '想要': want_text,
            '想要人数': parse_number(want_text),
            '卖家地区': (r.get('seller') or '').strip(),
            '卖家标签': (r.get('tag') or '').strip(),
            '商品链接': (r.get('link') or '').strip(),
            '关键词': keyword,
            '采集时间': now,
        }
        items.append(item)
    return items


def find_next_button(page):
    """找到翻页右箭头所在的按钮，找不到返回 None"""
    buttons = page.eles('css:button[class*="search-pagination-arrow-container"]')
    for b in buttons:
        if b.ele('css:[class*="search-pagination-arrow-right"]', timeout=0.2):
            return b
    return None


# ==================== GUI ====================
class XianyuApp:
    def __init__(self, root):
        self.root = root
        self.page = None
        self.stop_event = threading.Event()
        self.busy = False
        self.scrape_done = False

        self.cmd_queue = queue.Queue()
        self.log_queue = queue.Queue()

        self._build_ui()

        # 后台工作线程：所有浏览器操作都在这里顺序执行，避免跨线程冲突
        self.worker = threading.Thread(target=self._worker, daemon=True)
        self.worker.start()

        self.root.after(100, self._poll)
        self.root.protocol('WM_DELETE_WINDOW', self._on_close)

    # ---------- 界面 ----------
    def _build_ui(self):
        self.root.title('闲鱼搜索采集工具')
        self.root.minsize(660, 560)
        self.root.configure(bg=C_BG)
        self._btn_colors = {}

        # 顶部标题栏
        header = tk.Frame(self.root, bg=C_PRIMARY)
        header.pack(fill='x')
        tk.Label(header, text='闲鱼搜索采集工具', font=FONT_TITLE, fg='white', bg=C_PRIMARY).pack(
            anchor='w', padx=26, pady=(16, 2))
        tk.Label(header, text='自动翻页 · 数据去重 · 一键导出 Excel', font=FONT_SUB, fg='#d7e3ff', bg=C_PRIMARY).pack(
            anchor='w', padx=26, pady=(0, 16))

        body = tk.Frame(self.root, bg=C_BG)
        body.pack(fill='both', expand=True, padx=18, pady=16)

        # 参数卡片
        card = tk.Frame(body, bg=C_CARD, highlightbackground=C_BORDER, highlightthickness=1)
        card.pack(fill='x')

        self.var_keyword = tk.StringVar()
        self.var_pages = tk.StringVar(value='1')
        self.var_scroll = tk.StringVar(value='0.5-1.5')
        self.var_delay = tk.StringVar(value='2-5')

        form = tk.Frame(card, bg=C_CARD)
        form.pack(fill='x', padx=22, pady=(18, 8))

        rows = [
            ('搜索关键词', self.var_keyword, None),
            ('采集页数', self.var_pages, '直接回车默认为 1 页'),
            ('滚动间隔（秒）', self.var_scroll, '单值或 min-max 区间，区间则随机'),
            ('翻页间隔（秒）', self.var_delay, '单值或 min-max 区间，区间则随机'),
        ]
        for i, (label, var, hint) in enumerate(rows):
            tk.Label(form, text=label, font=FONT_LABEL, fg=C_TEXT, bg=C_CARD, anchor='w').grid(
                row=i, column=0, sticky='w', pady=7)
            tk.Entry(form, textvariable=var, font=FONT_UI, relief='flat', bg='#f7f9fc',
                     fg=C_TEXT, insertbackground=C_TEXT, width=26,
                     highlightthickness=1, highlightbackground=C_BORDER, highlightcolor=C_PRIMARY).grid(
                row=i, column=1, sticky='ew', padx=(16, 10), pady=7, ipady=5)
            if hint:
                tk.Label(form, text=hint, font=FONT_SUB, fg=C_MUTED, bg=C_CARD).grid(
                    row=i, column=2, sticky='w')
        form.columnconfigure(1, weight=1)

        # 按钮区
        btns = tk.Frame(card, bg=C_CARD)
        btns.pack(fill='x', padx=22, pady=(6, 20))
        self.btn_open = self._make_btn(btns, 'btn_open', '① 打开浏览器并登录', self.on_open, C_GREEN, C_GREEN_H)
        self.btn_start = self._make_btn(btns, 'btn_start', '② 开始采集', self.on_start, C_PRIMARY, C_PRIMARY_H)
        self.btn_stop = self._make_btn(btns, 'btn_stop', '■ 停止', self.on_stop, C_RED, C_RED_H, enabled=False)
        self.btn_open.pack(side='left', padx=(0, 10))
        self.btn_start.pack(side='left', padx=(0, 10))
        self.btn_stop.pack(side='left')

        # 日志卡片
        log_card = tk.Frame(body, bg=C_CARD, highlightbackground=C_BORDER, highlightthickness=1)
        log_card.pack(fill='both', expand=True, pady=(14, 0))

        log_head = tk.Frame(log_card, bg=C_CARD)
        log_head.pack(fill='x', padx=18, pady=(12, 6))
        tk.Label(log_head, text='运行日志', font=FONT_LABEL, fg=C_TEXT, bg=C_CARD).pack(side='left')
        self.lbl_status = tk.Label(log_head, text='● 待机', font=FONT_SUB, fg=C_MUTED, bg=C_CARD)
        self.lbl_status.pack(side='right')

        self.txt_log = scrolledtext.ScrolledText(
            log_card, height=13, state='disabled', wrap='word', relief='flat', borderwidth=0,
            bg=C_LOG_BG, fg=C_LOG_FG, insertbackground='white', font=FONT_MONO,
            padx=14, pady=10, highlightthickness=0)
        self.txt_log.pack(fill='both', expand=True, padx=12, pady=(0, 12))

        self._center_window()
        self.log('欢迎使用闲鱼采集工具。请先点击“打开浏览器并登录”。')

    def _center_window(self):
        self.root.update_idletasks()
        w, h = 700, 620
        x = (self.root.winfo_screenwidth() - w) // 2
        y = (self.root.winfo_screenheight() - h) // 3
        self.root.geometry(f'{w}x{h}+{x}+{y}')

    def _make_btn(self, parent, name, text, command, bg, hover, enabled=True):
        self._btn_colors[name] = (bg, hover)
        btn = tk.Button(parent, text=text, command=command, relief='flat', bd=0,
                        cursor='hand2', font=FONT_BTN, padx=16, pady=8,
                        highlightthickness=0, fg='white',
                        activebackground=hover, activeforeground='white',
                        disabledforeground='#ffffff',
                        bg=bg if enabled else C_DISABLED,
                        state='normal' if enabled else 'disabled')
        btn.bind('<Enter>', lambda e: btn.config(bg=hover) if btn['state'] == 'normal' else None)
        btn.bind('<Leave>', lambda e: btn.config(bg=bg) if btn['state'] == 'normal' else None)
        return btn

    def _set_btn(self, name, enabled):
        btn = getattr(self, name)
        bg, _ = self._btn_colors[name]
        btn.config(state='normal' if enabled else 'disabled',
                   bg=bg if enabled else C_DISABLED)

    def _set_status(self, text):
        if '停止' in text:
            color = C_RED
        elif '采集' in text:
            color = C_GREEN
        else:
            color = C_MUTED
        self.lbl_status.config(text=f'● {text}', fg=color)

    # ---------- 日志 ----------
    def log(self, msg):
        self.log_queue.put(str(msg))

    def _poll(self):
        # 取出日志
        try:
            while True:
                msg = self.log_queue.get_nowait()
                self.txt_log.configure(state='normal')
                self.txt_log.insert('end', msg + '\n')
                self.txt_log.see('end')
                self.txt_log.configure(state='disabled')
        except queue.Empty:
            pass

        # 采集结束后恢复按钮状态
        if self.scrape_done:
            self.scrape_done = False
            self.busy = False
            self._set_btn('btn_open', True)
            self._set_btn('btn_start', True)
            self._set_btn('btn_stop', False)
            self._set_status('待机')

        self.root.after(100, self._poll)

    # ---------- 后台线程 ----------
    def _worker(self):
        while True:
            cmd = self.cmd_queue.get()
            if cmd is None:
                break
            try:
                if cmd[0] == 'open':
                    self._do_open()
                elif cmd[0] == 'scrape':
                    self._do_scrape(cmd[1], cmd[2], cmd[3], cmd[4])
            except Exception as e:
                self.log(f'运行出错：{e}')
                self.scrape_done = True

    def _sleep(self, seconds):
        """可中断延时，返回 False 表示被停止"""
        if seconds is None:
            return True
        end = time.time() + seconds
        while time.time() < end:
            if self.stop_event.is_set():
                return False
            time.sleep(min(0.1, max(0, end - time.time())))
        return True

    def _wait_for(self, locator, timeout=20):
        """等待元素出现，可被停止"""
        end = time.time() + timeout
        while time.time() < end:
            if self.stop_event.is_set():
                return False
            try:
                if self.page.ele(locator, timeout=1):
                    return True
            except Exception:
                pass
            time.sleep(0.5)
        return False

    def _do_open(self):
        if self.page is None:
            self.log('正在打开浏览器……')
            self.page = ChromiumPage()
            self.page.get('https://www.goofish.com/')
            self.log('浏览器已打开，请在浏览器中完成登录。')
        else:
            self.log('浏览器已打开，如登录状态失效请刷新页面后重新登录。')

    def _do_scrape(self, keyword, max_pages, scroll_spec, page_delay_spec):
        try:
            if self.page is None:
                self.log('请先点击“打开浏览器并登录”。')
                return

            url = f'https://www.goofish.com/search?q={quote(keyword)}&spm=a21ybx.search.searchInput.0'
            self.log(f'正在打开搜索页：{keyword}')
            self.page.get(url)

            if not self._wait_for('css:a[class*="feeds-item-wrap"]', timeout=20):
                self.log('未找到商品，请确认已登录、无风控，或稍后重试。')
                return

            all_items = []
            seen_links = set()

            for page_no in range(1, max_pages + 1):
                if self.stop_event.is_set():
                    self.log('已停止。')
                    break

                self.log(f'开始采集第 {page_no} 页……')
                # 回到顶部后滚动到底，触发懒加载
                self.page.scroll.to_top()
                self.log('正在滚动加载本页商品……')
                for _ in range(6):
                    if self.stop_event.is_set():
                        break
                    self.page.scroll.to_bottom()
                    self._sleep(parse_delay(scroll_spec, 0.8))
                if self.stop_event.is_set():
                    break

                items = parse_page(self.page, keyword)
                new_items = [it for it in items if it['商品链接'] and it['商品链接'] not in seen_links]
                for it in new_items:
                    seen_links.add(it['商品链接'])
                all_items.extend(new_items)
                self.log(f'第 {page_no} 页：解析 {len(items)} 条，去重后新增 {len(new_items)} 条')

                if not new_items:
                    self.log('没有更多新数据，采集结束。')
                    break
                if page_no >= max_pages:
                    break

                # 翻页前延时
                next_btn = find_next_button(self.page)
                if not next_btn:
                    self.log('未找到下一页按钮，已到最后一页。')
                    break
                d = parse_delay(page_delay_spec, 3)
                self.log(f'等待 {d:.1f} 秒后翻页……')
                if not self._sleep(d):
                    break
                try:
                    next_btn.click()
                except Exception as e:
                    self.log(f'点击下一页失败：{e}')
                    break
                self._sleep(1.5)
                if not self._wait_for('css:a[class*="feeds-item-wrap"]', timeout=15):
                    self.log('翻页后未加载到商品，停止采集。')
                    break

            if not all_items:
                self.log('没有采集到任何数据。')
                return

            df = pd.DataFrame(all_items)
            timestamp = datetime.now().strftime('%Y%m%d_%H%M%S')
            filename = f'闲鱼_{keyword}_{timestamp}.xlsx'
            df.to_excel(filename, index=False)
            self.log(f'采集完成，共 {len(df)} 条，已保存到：{filename}')
        finally:
            self.scrape_done = True

    # ---------- 按钮回调 ----------
    def on_open(self):
        self.cmd_queue.put(('open',))

    def on_start(self):
        if self.busy:
            return
        keyword = self.var_keyword.get().strip()
        if not keyword:
            messagebox.showwarning('提示', '请输入搜索关键词')
            return
        pages_text = self.var_pages.get().strip()
        max_pages = int(pages_text) if pages_text.isdigit() and int(pages_text) > 0 else 1

        self.busy = True
        self.scrape_done = False
        self.stop_event.clear()
        self._set_btn('btn_open', False)
        self._set_btn('btn_start', False)
        self._set_btn('btn_stop', True)
        self._set_status('采集中')

        self.cmd_queue.put(('scrape', keyword, max_pages,
                            self.var_scroll.get(), self.var_delay.get()))

    def on_stop(self):
        self.log('正在停止（等待当前动作结束）……')
        self.stop_event.set()
        self._set_status('停止中')

    def _on_close(self):
        self.stop_event.set()
        try:
            self.cmd_queue.put(None)
        except Exception:
            pass
        try:
            if self.page is not None:
                self.page.quit()
        except Exception:
            pass
        self.root.destroy()


def main():
    root = tk.Tk()
    XianyuApp(root)
    root.mainloop()


if __name__ == '__main__':
    main()
