# Simplified Chinese edition — method and provenance

**Source:** `paper/main-zh-Hant.tex` (the Traditional Chinese companion)
**Output:** `paper/main-zh-Hans.tex` and `paper/RiemannWorld-Preprint-ZH-CN.pdf` (22 pages)

## How it was produced

1. The Traditional Chinese source was converted with OpenCC's tw2s chain (Taiwan standard to Simplified): the phrase dictionaries `TWPhrasesRev`, `TWVariants` and `TSPhrases` first, then `TSPhrases` and `TSCharacters` over the whole text. The dictionaries are fetched at run time from the OpenCC repository (Apache-2.0) and are not redistributed here.
2. A reviewed list of term overrides was applied where the dictionary output is wrong or non-idiomatic for this text. Examples: 核心 (core) where the dictionary chose 内核 (kernel); 向量 where it chose 矢量; 位 where it chose 比特; 存储 where it chose 保存; 方程 where it kept 方程式; 离线 where it chose 脱机; 默认 where it kept 预设; 指标 where it chose 指针; 推理 where it kept 推论; 预先注册 where it produced 预先登录; 毫米 and 米 for 公厘 and 公尺; 幺正 for 么正; 激活值 for 启动值; and the mainland name of the CC BY 4.0 licence. The complete list is `OVERRIDES` in `scripts/convert_zh_hans.py`.
3. Three edition-specific edits followed: the CJK font (`Songti SC`), the title line (简体中文伴随本) and the build comment.
4. The PDF was built with tectonic 0.17.0 (XeTeX): `cd paper && tectonic -X compile main-zh-Hans.tex && mv main-zh-Hans.pdf RiemannWorld-Preprint-ZH-CN.pdf`.

## What was checked

- The build logs no missing characters, and the PDF has 22 pages, the same as the Traditional edition.
- The extracted text carries no Traditional-only form of a converted term, and the declaration counts (207, 88, 295), the Lean version (4.36.0) and the DOI are unchanged.
- Gate 0 passes with the new source, and the claim registry requires the literal `207` to appear in `paper/main-zh-Hans.tex` as it does in the other editions.

## Disclosure

The conversion and the term review were carried out by the AI assistant disclosed in `docs/TOOL-DISCLOSURE.md`, under the direction of the author of record, who remains the sole author and is accountable for the text. The wording follows the Traditional Chinese companion; the only changes are the script conversion, the term overrides listed in the script, and the three edition-specific edits.
