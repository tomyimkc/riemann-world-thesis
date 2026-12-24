# REPORT — Riemann-World™ 公开验证套件（简体中文）

**作者：** 严健锵（Kin Cheong Yim）· `tomyimkc` · 独立研究者，香港 · ORCID `0009-0005-9520-0033`
**仓库：** `tomyimkc/riemann-world-thesis` · **版本：** `v1.0.0` · **日期：** 2026-12-24
**DOI：** `10.5281/zenodo.XXXXXXX`（占位符，于发布时铸造，之后回填至本文件、`CITATION.cff` 与 `EVIDENCE-TO-CLAIM-MATRIX.md`）
**姊妹文件：** `REPORT.md`（English）· `REPORT.zh-Hant.md`（繁體中文）

> 本套件发布的是**证明，不是产品**。内容包括数学、机器检验的证明切片、独立验证器切片、附收据与哈希的基准摘要、证据矩阵、失败展示，以及许可与引用文件。生产引擎保持私有。

---

## 1. 这里有什么、没有什么

| 这里有 | 刻意不包含 |
| :-- | :-- |
| 七章专论大纲，含方程、表格与图规格（`paper/THESIS-OUTLINE.md`） | 生产用 `riemann_world` 第 1–15 期源码树 |
| 核心 Lean 4.36.0 证明切片与单命令检查器（`sample/`） | 原生 Sculta™ B-Rep 编译器及其分片规则 |
| 仅用标准库的验证器切片，重新检验已发布方程（`verifier/`） | ComfyUI 与 video-DiT 生产编排器、检查点、数据集 |
| 将每项主张绑定到收据与 SHA-256 的证据矩阵 | 现场采集、MCAP 录制、硬件遥测 |
| 含证伪闸门的失败展示 | 标定注册表与自标定流程 |
| 29 条收据摘要与两个源码树摘要 | 内部主机名、端口、SSH 别名、API 密钥 |
| 授权、`.zenodo.json`、`CITATION.cff` | 任何真实个人数据；所有角色均为合成（`Actor A–G`、`S01–S07`） |

## 2. 十秒验证

```sh
sh sample/check.sh                              # Lean 4.36.0 核心切片，零 sorry
sh sample-mathlib/check.sh                     # Mathlib v4.36.0 层，47 条定理，零 sorry
python3 verifier/riemann_world_verifier.py     # 独立重新实现 + 收据哈希
python3 verifier/exr_aov_header_check.py --selftest
python3 verifier/validate_snapshot.py --selftest
python3 scripts/verify_artifacts.py             # 以 SHA256SUMS 检查现存收据
```

核心 Lean 切片不需要 Mathlib、不需要 lake 项目、不需要下载。Mathlib 层需要依赖缓存：首次运行需 `lake update && lake exe cache get`，需要网络与约 7 GB 磁盘，之后重放约十秒。Python 工具不需要网络。

## 3. 主要结果与证据等级

| 结果 | 数值 | 等级 | 收据 |
| :-- | :-- | :-- | :-- |
| 10 米处 FP16 多图幅定位误差 | 平均 1.9632 毫米、RMS 1.2158 毫米 | hardware-benchmarked | `R-bench`、`R-bench2` |
| 同距离原始 BF16 ECEF 误差 | 约 4.11 公里 | hardware-benchmarked | `R-bench`、`R-bench2` |
| 走廊漫游 | 60 米、5 图幅、4 次交接、0 次穿透 | hardware-benchmarked | `R-bench`、`R-bench2` |
| ζ 零点＋对数质数对角旁瓣抑制 | 4.99 倍（1.0000 至 0.2003） | hardware-benchmarked | `R-bench`、`R-bench2` |
| Cayley 原始相对漂移（100 步） | 1.06e-5 至 1.63e-5 | hardware-benchmarked | `R-bench`、`R-bench2` |
| 注入破坏下的 Huber 尺度锁定 | 1.0673 毫米（0.0219%） | hardware-benchmarked | `R-report`、`R-metric` |
| 地平线尺度呼吸（15 米至 5,000 米） | 0.000000 毫米 | hardware-benchmarked | `R-report` |
| Sculta 舞台合成 | z 误差 0.000191 毫米、水密、非流形边 0 | hardware-benchmarked | `R-report` |
| 决定性重放 | 覆盖 XOR 0 像素、opacity p99 4.77e-7、camera delta 0.0 | hardware-benchmarked | `R-replay`、`R-replay2` |
| 跨机器合成重现 | Mac 与 Jetson CPU 在 1,433,600 条回波上完全一致 | hardware-benchmarked | `R-wheel` |
| 完整候选测试套件（当前树） | **563 通过、177.37 秒**，退出码 0，零收集错误 | hardware-benchmarked | `R-recheck-20261224` |
| Lean 证明切片 | 核心：四组定理；Mathlib：九个模块、207 条定理与 88 条引理——均零 `sorry` | formally-proved | `sample/check.sh`、`sample-mathlib/check.sh` |
| 独立验证器切片 | 5/5 检查通过；收据哈希 `5319f828…7bba` | hardware-benchmarked | `verifier/riemann_world_verifier.py` |

## 4. 对架构描述所做的更正

以下工作架构描述中的说法**未获收据支持**，已于起草前更正。每一项都是刻意的可信度选择。

1. 「米级原始 BF16 ECEF 抖动」——实测误差约 4.11 公里。
2. 「消除有理多尺度共振」——抑制仅限对角（4.99 倍）；轴向旁瓣仍为 0.72 至 0.76。
3. 「零能量爆炸」——实测漂移为 100 步 1.06e-5 至 1.63e-5，且存在重新归一化步骤。
4. 「100 dB 重访 PSNR」——缓存同一性产物；有意义的数字是 180 度整合 PSNR 34.48／34.49 dB。
5. 「4K 多角色视频」——没有任何 4K 收据；度量闸门为 192×128。
6. 「亚毫米薄墙精度」——门洞收据的 p99 仍为 733.95 毫米与 2,226.875 毫米，且为合成精确平面房间。
7. 「无缝图幅交接」——已加限定：4 次交接、两次运行间净空 1.41 至 1.60 米，且交接误差仅为表示精度。
8. 开环导航——修正前 27 次穿透；不安全。
9. 现场 JT128 配准——未经验证；两个竞争安装估计，均未采用。
10. 290 项测试收据——历史记录；当前代码树由 2026-12-24 的 563 项运行认证（`T-07`）。起草期间「收据所依赖模块已缺失」之说为误，已撤回（`T-06`）。
11. 清单——两棵私有树中均不存在 `physics/` 包与 `relight_sh3_palette.py`；`hk_*` 模块仅存在于 `PRIVATE-CORE`。
12. 第五支柱——验证器耗时、干净底板一致性、离轴视锥实测、站姿滑移、96 Hz 避障、clothoid 与最小加加速度运动学、1,224.6 毫米对照组、柱廊崩溃、EXP-02/03 与 Sim(3) A/B **均无收据**，以 `candidate` 发布。
13. 「比 bfloat16 多 8 倍尾数精度」——改述为数值格式的算术性质，而非量测结果。

## 5. 发布前必须补上的缺口

1. **已关闭——完整测试套件已重新运行。** 当前候选树于 2026-12-24 收集 563 项并全部通过，耗时 177.37 秒，零收集错误（`T-07`、`R-recheck-20261224`），记录已哈希进 `SHA256SUMS`。候选树若变更须重新运行。起草期间「290 项收据所测试的模块已不存在」之说为误，已撤回（`T-06`）。
2. **干净的私有核心状态。** `PRIVATE-CORE` 有 44 个未提交修改，`PRIVATE-PHASES13-15` 不是 git 检出（`P-01`、`P-02`）。要么提交，要么明确以工作树摘要为准。
3. **第五支柱收据或明确的 `candidate` 标注。** 目前有十二项主张没有收据（`U-01`–`U-10`、`U-13`、`U-14`）。提供路径，或保留标注。
4. **Lean 等级已于两层记录。** `EVIDENCE-TO-CLAIM-MATRIX.md` 第 3 节的形式行均为 `formally-proved`：`F-01`–`F-08` 由 `sh sample/check.sh` 验证，`F-09`–`F-13` 由 `sh sample-mathlib/check.sh` 验证，两者均 `OK: 0 sorry`、退出码 0。该节的范围限制仍然成立——三维收缩映射未被证明为 C¹ 微分同胚，且未形式化蕴含锥、Log-Cholesky 参数化或射线锥语句。
5. **去标识化审计。** 首次公开推送前，对整棵公开树 grep 绝对路径、主机名、端口、SSH 别名、API 密钥、私有数据集或模型标识符，以及真实个人。
6. **精度表的栏位标签。** 两栏是不同的统计量——三维欧氏误差平均（1.9632 毫米）与逐轴 RMS（1.2158 毫米，其三维 RMS 为 2.1058 毫米）——但收据的摘要表头省略了代码中已有的限定语。须重新标示表 4.1 并补上三维 RMS 栏（`EVIDENCE-TO-CLAIM-MATRIX.md` 第 4.1 节）。
7. **已发布的公式有误。** 外分支雅可比系数原发布为 `f'(r)/r − f(r)/r²`，正确系数为 `f'(r)/r² − f(r)/r³`。已于大纲与 `paper/main.tex` 中更正；专利草稿保存于学术套件之外，不属于本套件。接缝结果不受影响，因两系数在 `r = r0` 处皆为零。见 `FAILURE-SHOWCASE.md` 第 22 节。

## 6. 不主张的范围

- **开环导航不是安全导航。** 基准在修正前记录 27 次穿透；零穿透数字仅描述修正后状态（`FAILURE-SHOWCASE.md` 第 2 节）。
- **不存在 4K 多角色视频收据。** 度量闸门为 192×128（见第 4 节）。
- **不主张亚毫米薄墙与拱形门洞保真度。** 门洞收据在合成精确平面房间上 p99 仍为 733.95 毫米与 2,226.875 毫米（`U-12`、`N-11`）。
- **现场 JT128 配准未经验证。** 存在两个竞争安装估计，均未采用。
- **无收据的第五支柱主张维持 `candidate`。** 十二项主张没有收据（`U-01`–`U-10`、`U-13`、`U-14`）。
- **图幅交接已加限定。** 两次运行共 4 次交接、净空 1.41 至 1.60 米；交接误差仅为表示精度。
- **两次独立基准运行结果不同时，不主张任何置信区间。**
- **不描述亦不主张私有生产引擎。** 本套件不描述任何已部署的生产系统。

## 7. 授权与引用

- 专论、报告与文档：**CC BY 4.0**（`LICENSE-THESIS.md`）；须署名。CC BY 4.0 不授予专利授权，且 Riemann-World™、Sculta™ 与 LRFM World Twin™ 商标予以保留。
- Lean 证明与验证器脚本：**评估与非商业学术署名授权**（`LICENSE-VERIFICATION-SAMPLE.md`），以引用为条件。
- 专利草稿、申请时程、IP 策略与商业授权文件保存于学术套件之外，不属于本套件。
- **绝不使用 Apache-2.0，绝不使用 MIT。**

建议引用格式：

```text
Yim, Kin Cheong (2026). Riemann-World™: A Multi-Chart Riemannian Digital Twin for
Planetary-to-Millimetre Geospatial Scenes. tomyimkc/riemann-world-thesis, v1.0.0.
DOI: 10.5281/zenodo.XXXXXXX · ORCID: 0009-0005-9520-0033
```

## 8. 接下来看哪里

| 问题 | 文件 |
| :-- | :-- |
| 专论主张什么、如何组织？ | `paper/THESIS-OUTLINE.md` |
| 哪个数字由哪份收据支撑？ | `EVIDENCE-TO-CLAIM-MATRIX.md` |
| 什么失败了、什么未解决、什么不主张？ | `FAILURE-SHOWCASE.md` |
| 哪些公开、哪些保留？ | `PUBLIC-VS-PRIVATE-PARTITION.md` |
| 哪些经机器检验、哪些没有？ | `TOOLCHAIN.md`、`sample/RiemannWorldProofs.lean` |
| 授权条款为何、如何引用？ | `LICENSE-THESIS.md`、`LICENSE-VERIFICATION-SAMPLE.md`、`CITATION.cff` |
| 工具如何使用、谁负责？ | `docs/TOOL-DISCLOSURE.md`、`docs/LEIDEN-ALIGNMENT.md` |

专利草稿、申请时程、IP 策略与商业授权文件保存于学术套件之外，不属于本套件。

---

*本文件为供注册专利代理人或律师审阅之技术与策略准备文件，不构成法律意见。唯一作者对本套件中每项主张负责；任何 AI 工具均非作者或发明人。*
