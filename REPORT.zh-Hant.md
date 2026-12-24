# REPORT — Riemann-World™ 公開驗證套件（繁體中文）

**作者：** 嚴健鏘（Kin Cheong Yim）· `tomyimkc` · 獨立研究者，香港 · ORCID `0009-0005-9520-0033`
**儲存庫：** `tomyimkc/riemann-world-thesis` · **版本：** `v1.0.0` · **日期：** 2026-12-24
**DOI：** `10.5281/zenodo.XXXXXXX`（佔位符，於發布時鑄造，之後回填至本檔、`CITATION.cff` 與 `EVIDENCE-TO-CLAIM-MATRIX.md`）
**姊妹檔：** `REPORT.md`（English）· `REPORT.zh-Hans.md`（简体中文）

> 本套件發布的是**證明，不是產品**。內容包含數學、機器檢驗的證明切片、獨立驗證器切片、附收據與雜湊的基準摘要、證據矩陣、失敗展示，以及授權與引用檔案。生產引擎維持私有。

---

## 1. 這裡有什麼、沒有什麼

| 這裡有 | 刻意不包含 |
| :-- | :-- |
| 七章專論大綱，含方程式、表格與圖規格（`paper/THESIS-OUTLINE.md`） | 生產用 `riemann_world` 第 1–15 期原始碼樹 |
| 核心 Lean 4.36.0 證明切片與單一指令檢查器（`sample/`） | 原生 Sculta™ B-Rep 編譯器及其分片規則 |
| 僅用標準庫的驗證器切片，重新檢驗已發布方程式（`verifier/`） | ComfyUI 與 video-DiT 生產協調器、檢查點、資料集 |
| 將每項主張綁定到收據與 SHA-256 的證據矩陣 | 現場擷取、MCAP 錄製、硬體遙測 |
| 含證偽閘門的失敗展示 | 校正登錄檔與自校正流程 |
| 29 筆收據摘要與兩個原始碼樹摘要 | 內部主機名稱、連接埠、SSH 別名、API 金鑰 |
| 授權、`.zenodo.json`、`CITATION.cff` | 任何真實個人資料；所有角色皆為合成（`Actor A–G`、`S01–S07`） |

## 2. 十秒驗證

```sh
sh sample/check.sh                              # Lean 4.36.0 核心切片，零 sorry
sh sample-mathlib/check.sh                     # Mathlib v4.36.0 層，47 條定理，零 sorry
python3 verifier/riemann_world_verifier.py     # 獨立重新實作 + 收據雜湊
python3 verifier/exr_aov_header_check.py --selftest
python3 verifier/validate_snapshot.py --selftest
python3 scripts/verify_artifacts.py             # 以 SHA256SUMS 檢查現存收據
```

核心 Lean 切片不需要 Mathlib、不需要 lake 專案、不需要下載。Mathlib 層需要相依快取：首次執行需 `lake update && lake exe cache get`，需要網路與約 7 GB 磁碟，之後重播約十秒。Python 工具不需要網路。

## 3. 主要結果與證據等級

| 結果 | 數值 | 等級 | 收據 |
| :-- | :-- | :-- | :-- |
| 10 公尺處 FP16 多圖幅定位誤差 | 平均 1.9632 公釐、RMS 1.2158 公釐 | hardware-benchmarked | `R-bench`、`R-bench2` |
| 同距離原始 BF16 ECEF 誤差 | 約 4.11 公里 | hardware-benchmarked | `R-bench`、`R-bench2` |
| 走廊漫遊 | 60 公尺、5 圖幅、4 次交接、0 次穿透 | hardware-benchmarked | `R-bench`、`R-bench2` |
| ζ 零點＋對數質數對角旁瓣抑制 | 4.99 倍（1.0000 至 0.2003） | hardware-benchmarked | `R-bench`、`R-bench2` |
| Cayley 原始相對漂移（100 步） | 1.06e-5 至 1.63e-5 | hardware-benchmarked | `R-bench`、`R-bench2` |
| 注入破壞下的 Huber 尺度鎖定 | 1.0673 公釐（0.0219%） | hardware-benchmarked | `R-report`、`R-metric` |
| 地平線尺度呼吸（15 公尺至 5,000 公尺） | 0.000000 公釐 | hardware-benchmarked | `R-report` |
| Sculta 舞台合成 | z 誤差 0.000191 公釐、水密、非流形邊 0 | hardware-benchmarked | `R-report` |
| 決定性重播 | 覆蓋 XOR 0 像素、opacity p99 4.77e-7、camera delta 0.0 | hardware-benchmarked | `R-replay`、`R-replay2` |
| 跨機器合成重現 | Mac 與 Jetson CPU 在 1,433,600 筆回波上完全一致 | hardware-benchmarked | `R-wheel` |
| 完整候選測試套件（當前樹） | **563 通過、177.37 秒**，退出碼 0，零收集錯誤 | hardware-benchmarked | `R-recheck-20261224` |
| Lean 證明切片 | 核心：四組定理；Mathlib：九個模組、207 條定理與 88 條引理——皆零 `sorry` | formally-proved | `sample/check.sh`、`sample-mathlib/check.sh` |
| 獨立驗證器切片 | 5/5 檢查通過；收據雜湊 `5319f828…7bba` | hardware-benchmarked | `verifier/riemann_world_verifier.py` |

## 4. 對架構描述所做的更正

以下工作架構描述中的說法**未獲收據支持**，已於起草前更正。每一項都是刻意的可信度選擇。

1. 「公尺級原始 BF16 ECEF 抖動」——實測誤差約 4.11 公里。
2. 「消除有理多尺度共振」——抑制僅限對角（4.99 倍）；軸向旁瓣仍為 0.72 至 0.76。
3. 「零能量爆炸」——實測漂移為 100 步 1.06e-5 至 1.63e-5，且存在重新歸一化步驟。
4. 「100 dB 重訪 PSNR」——快取同一性產物；有意義的數字是 180 度整合 PSNR 34.48／34.49 dB。
5. 「4K 多角色影片」——沒有任何 4K 收據；度量閘門為 192×128。
6. 「次毫米薄牆精度」——門洞收據的 p99 仍為 733.95 公釐與 2,226.875 公釐，且為合成精確平面房間。
7. 「無縫圖幅交接」——已加限定：4 次交接、兩次執行間淨空 1.41 至 1.60 公尺，且交接誤差僅為表示精度。
8. 開環導航——修正前 27 次穿透；不安全。
9. 現場 JT128 配準——未經驗證；兩個競爭安裝估計，皆未採用。
10. 290 項測試收據——歷史紀錄；當前程式樹由 2026-12-24 的 563 項執行認證（`T-07`）。起草期間「收據所依賴模組已缺失」之說法為誤，已撤回（`T-06`）。
11. 清單——兩棵私有樹中皆不存在 `physics/` 套件與 `relight_sh3_palette.py`；`hk_*` 模組僅存在於 `PRIVATE-CORE`。
12. 第五支柱——驗證器耗時、乾淨底板一致性、離軸視錐實測、站姿滑移、96 Hz 避障、clothoid 與最小加加速度運動學、1,224.6 公釐對照組、柱廊崩潰、EXP-02/03 與 Sim(3) A/B **皆無收據**，以 `candidate` 發布。
13. 「比 bfloat16 多 8 倍尾數精度」——改述為數值格式的算術性質，而非量測結果。

## 5. 發布前必須補上的缺口

1. **已關閉——完整測試套件已重新執行。** 當前候選樹於 2026-12-24 收集 563 項並全數通過，耗時 177.37 秒，零收集錯誤（`T-07`、`R-recheck-20261224`），紀錄已雜湊進 `SHA256SUMS`。候選樹若變更須重新執行。起草期間「290 項收據所測試的模組已不存在」之說法為誤，已撤回（`T-06`）。
2. **乾淨的私有核心狀態。** `PRIVATE-CORE` 有 44 個未提交修改，`PRIVATE-PHASES13-15` 不是 git 檢出（`P-01`、`P-02`）。要麼提交，要麼明確以工作樹摘要為準。
3. **第五支柱收據或明確的 `candidate` 標註。** 目前有十二項主張沒有收據（`U-01`–`U-10`、`U-13`、`U-14`）。提供路徑，或保留標註。
4. **Lean 等級已於兩層記錄。** `EVIDENCE-TO-CLAIM-MATRIX.md` 第 3 節的形式列皆為 `formally-proved`：`F-01`–`F-08` 由 `sh sample/check.sh` 驗證，`F-09`–`F-13` 由 `sh sample-mathlib/check.sh` 驗證，兩者皆 `OK: 0 sorry`、退出碼 0。該節的範圍限制仍然成立——三維收縮映射未被證明為 C¹ 微分同胚，且未形式化蘊涵錐、Log-Cholesky 參數化或射線錐語句。
5. **去識別化稽核。** 首次公開推送前，對整棵公開樹 grep 絕對路徑、主機名稱、連接埠、SSH 別名、API 金鑰、私有資料集或模型識別字、以及真實個人。
6. **精度表的欄位標籤。** 兩欄是不同的統計量——三維歐氏誤差平均（1.9632 公釐）與逐軸 RMS（1.2158 公釐，其三維 RMS 為 2.1058 公釐）——但收據的摘要表頭省略了程式碼中已有的限定語。須重新標示表 4.1 並補上三維 RMS 欄（`EVIDENCE-TO-CLAIM-MATRIX.md` 第 4.1 節）。
7. **已發布的公式有誤。** 外分支雅可比係數原發布為 `f'(r)/r − f(r)/r²`，正確係數為 `f'(r)/r² − f(r)/r³`。已於大綱與 `paper/main.tex` 中更正；專利草稿保存於學術套件之外，不屬於本套件。接縫結果不受影響，因兩係數在 `r = r0` 處皆為零。見 `FAILURE-SHOWCASE.md` 第 22 節。

## 6. 不主張的範圍

- **開環導航不是安全導航。** 基準在修正前記錄 27 次穿透；零穿透數字僅描述修正後狀態（`FAILURE-SHOWCASE.md` 第 2 節）。
- **不存在 4K 多角色影片收據。** 度量閘門為 192×128（見第 4 節）。
- **不主張次毫米薄牆與拱形門洞保真度。** 門洞收據在合成精確平面房間上 p99 仍為 733.95 公釐與 2,226.875 公釐（`U-12`、`N-11`）。
- **現場 JT128 配準未經驗證。** 存在兩個競爭安裝估計，皆未採用。
- **無收據的第五支柱主張維持 `candidate`。** 十二項主張沒有收據（`U-01`–`U-10`、`U-13`、`U-14`）。
- **圖幅交接已加限定。** 兩次執行共 4 次交接、淨空 1.41 至 1.60 公尺；交接誤差僅為表示精度。
- **兩次獨立基準執行結果不同時，不主張任何信賴區間。**
- **不描述亦不主張私有生產引擎。** 本套件不描述任何已部署的生產系統。

## 7. 授權與引用

- 專論、報告與文件：**CC BY 4.0**（`LICENSE-THESIS.md`）；須署名。CC BY 4.0 不授予專利授權，且 Riemann-World™、Sculta™ 與 LRFM World Twin™ 商標予以保留。
- Lean 證明與驗證器腳本：**評估與非商業學術署名授權**（`LICENSE-VERIFICATION-SAMPLE.md`），以引用為條件。
- 專利草稿、申請時程、IP 策略與商業授權文件保存於學術套件之外，不屬於本套件。
- **絕不使用 Apache-2.0，絕不使用 MIT。**

建議引用格式：

```text
Yim, Kin Cheong (2026). Riemann-World™: A Multi-Chart Riemannian Digital Twin for
Planetary-to-Millimetre Geospatial Scenes. tomyimkc/riemann-world-thesis, v1.0.0.
DOI: 10.5281/zenodo.XXXXXXX · ORCID: 0009-0005-9520-0033
```

## 8. 接下來看哪裡

| 問題 | 檔案 |
| :-- | :-- |
| 專論主張什麼、如何組織？ | `paper/THESIS-OUTLINE.md` |
| 哪個數字由哪份收據支撐？ | `EVIDENCE-TO-CLAIM-MATRIX.md` |
| 什麼失敗了、什麼未解決、什麼不主張？ | `FAILURE-SHOWCASE.md` |
| 哪些公開、哪些保留？ | `PUBLIC-VS-PRIVATE-PARTITION.md` |
| 哪些經機器檢驗、哪些沒有？ | `TOOLCHAIN.md`、`sample/RiemannWorldProofs.lean` |
| 授權條款為何、如何引用？ | `LICENSE-THESIS.md`、`LICENSE-VERIFICATION-SAMPLE.md`、`CITATION.cff` |
| 工具如何使用、誰負責？ | `docs/TOOL-DISCLOSURE.md`、`docs/LEIDEN-ALIGNMENT.md` |

專利草稿、申請時程、IP 策略與商業授權文件保存於學術套件之外，不屬於本套件。

---

*本文件為供註冊專利代理人或律師審閱之技術與策略準備文件，不構成法律意見。唯一作者對本套件中每項主張負責；任何 AI 工具均非作者或發明人。*
