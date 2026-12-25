#!/usr/bin/env python3
# Riemann-World public verification package.
# Copyright (c) 2026 Kin Cheong Yim. All rights reserved.
# Licensed under LICENSE-VERIFICATION-SAMPLE.md (Non-Commercial Evaluation).
"""Convert the Traditional Chinese companion source into the Simplified Chinese edition.

Method: OpenCC's tw2s chain (Taiwan standard to Simplified) in two stages -- the phrase
dictionaries TWPhrasesRev, TWVariants and TSPhrases first, then TSPhrases and TSCharacters
over the whole text -- followed by the reviewed term overrides in OVERRIDES and the three
edition-specific edits in EDITS. See docs/ZH-HANS-EDITION.md.

The dictionaries are not redistributed. Fetch them into a directory first:

    for f in TSPhrases TSCharacters TWPhrasesRev TWVariants; do
      curl -sSL -o "$f.txt" \
        "https://raw.githubusercontent.com/BYVoid/OpenCC/master/data/dictionary/$f.txt"
    done

Usage: python3 scripts/convert_zh_hans.py <dict-dir> paper/main-zh-Hant.tex paper/main-zh-Hans.tex
"""
from __future__ import annotations

import sys

OVERRIDES = [
    ("内核连续不变量", "核心连续不变量"),
    ("内核保证什么", "核心保证什么"),
    ("内核层", "核心层"),
    ("& 内核 &", "& 核心 &"),
    ("Cayley 内核范数守恒", "Cayley 核心范数守恒"),
    ("内核 Lean", "核心 Lean"),
    ("创建", "建立"),
    ("指针", "指标"),
    ("预设", "默认"),
    ("脱机", "离线"),
    ("行程", "进程"),
    ("对抗性审阅发现", "对抗性审计发现"),
    ("截取", "采集"),
    ("调色盘", "调色板"),
    ("么正", "幺正"),
    ("启动值", "激活值"),
    ("预先登录", "预先注册"),
    ("已登录 Riemann", "已注册 Riemann"),
    ("工作阶段", "会话"),
    ("图砖", "瓦片"),
    ("量测", "测量"),
    ("公厘", "毫米"),
    ("公尺", "米"),
    ("保存库", "仓库"),
    ("保存", "存储"),
    ("矢量", "向量"),
    ("串行", "序列"),
    ("数据源比特遮罩", "数据源位掩码"),
    ("来源比特", "来源位"),
    ("比特", "位"),
    ("方程式", "方程"),
    ("推论", "推理"),
    ("运行期", "运行时"),
    ("实作", "实现"),
    ("出货代码", "生产代码"),
    ("授权", "许可"),
    ("创用 CC", "知识共享"),
    ("姓名标示", "署名"),
]

EDITS = [
    ("\\setCJKmainfont{Songti TC}", "\\setCJKmainfont{Songti SC}"),
    ("繁体中文伴随本", "简体中文伴随本"),
    ("tectonic main-zh-Hant.tex", "tectonic main-zh-Hans.tex"),
]


def load(directory, name):
    table = {}
    with open(directory + "/" + name, encoding="utf-8") as handle:
        for line in handle:
            line = line.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) < 2:
                continue
            values = [v for v in parts[1].split(" ") if v]
            if parts[0] and values:
                table[parts[0]] = values[0]
    return table


def is_cjk(ch):
    code = ord(ch)
    return 0x3400 <= code <= 0x4DBF or 0x4E00 <= code <= 0x9FFF or 0xF900 <= code <= 0xFAFF


def run(text, phrases, characters=None):
    longest = max(len(key) for key in phrases)
    out = []
    i, n = 0, len(text)
    while i < n:
        matched = None
        for length in range(min(longest, n - i), 1, -1):
            value = phrases.get(text[i:i + length])
            if value is not None:
                matched = (text[i:i + length], value)
                break
        if matched:
            out.append(matched[1])
            i += len(matched[0])
            continue
        ch = text[i]
        if is_cjk(ch):
            value = phrases.get(ch)
            if value is None and characters is not None:
                value = characters.get(ch)
            out.append(value if value is not None else ch)
        else:
            out.append(ch)
        i += 1
    return "".join(out)


def main():
    if len(sys.argv) != 4:
        print(__doc__)
        return 2
    directory, source, output = sys.argv[1], sys.argv[2], sys.argv[3]
    ts_phrases = load(directory, "TSPhrases.txt")
    ts_characters = load(directory, "TSCharacters.txt")
    stage1 = dict(ts_phrases)
    stage1.update(load(directory, "TWVariants.txt"))
    stage1.update(load(directory, "TWPhrasesRev.txt"))
    with open(source, encoding="utf-8") as handle:
        text = handle.read()
    text = run(run(text, stage1), ts_phrases, ts_characters)
    for old, new in OVERRIDES + EDITS:
        count = text.count(old)
        if count == 0:
            print("note: not present:", old)
        text = text.replace(old, new)
        print("%4d  %s -> %s" % (count, old, new))
    with open(output, "w", encoding="utf-8") as handle:
        handle.write(text)
    leftover = sorted(ch for ch in set(text) if ts_characters.get(ch, ch) != ch)
    print("characters left in Traditional form:", " ".join(leftover) or "none")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
