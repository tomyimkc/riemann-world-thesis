# Tool and Computational Resource Disclosure

**Author of record:** Kin Cheong Yim (嚴健鏘) · ORCID [0009-0005-9520-0033](https://orcid.org/0009-0005-9520-0033) · Independent Researcher, Hong Kong
**Repository:** `tomyimkc/riemann-world-thesis` · **Version:** 1.0.0 · **Last reviewed:** 2026-12-24

This is the "Tool and computational resource disclosure" for the Riemann-World™ public verification repository. It follows recommendation 01 ("Disclose tool use") of the Leiden Declaration on Artificial Intelligence and Mathematics (DOI [10.5281/zenodo.20302944](https://doi.org/10.5281/zenodo.20302944); see `docs/LEIDEN-ALIGNMENT.md`). It is a factual disclosure, not legal advice.

## 1. Authorship and accountability

- The **human author of record is the sole author and inventor**. The author is accountable for every claim, theorem, number, citation and statement published under this repository, and for the correctness and adequacy of the arguments and results.
- An **AI assistant** (a large language model based coding assistant) was used to draft and edit text, document structure and code scaffolding. **The AI assistant is not an author, contributor in the authorship sense, or inventor.** Every statement attributed to the author has been reviewed and approved by the human author.
- Tools are disclosed as tools. No tool, benchmark runner or proof assistant is credited as an author or inventor.

## 2. Tools evidenced by receipts

| Tool or resource | Version | Role in this work | Receipt or evidence | Tier / note |
| :-- | :-- | :-- | :-- | :-- |
| Python | 3.12.13 | Runtime for the test suites and benchmark scripts | `PRIVATE-PHASES13-15/outputs/validation/recheck.log` (recorded 2026-12-15) | `hardware-benchmarked`, point-in-time |
| pytest | 9.2.0 | Test runner for the full suite | `PRIVATE-PHASES13-15/outputs/validation/recheck.log`: 290 passed in 121.58 s, recorded 2026-12-15. Point-in-time: the current candidate tree no longer contains modules that receipt exercises, so it does not certify today's tree; a fresh full-suite run is required before publication | `hardware-benchmarked`, point-in-time |
| PyTorch | Exact version not recorded in the public receipts — `VERIFY` | Tensor and autograd operations for the 4D Gaussian splatting and flow-matching components, and the test suite | `PRIVATE-PHASES13-15/outputs/validation/recheck.log`, `benchmarks.log`, `benchmark-metal.log` | Implementation dependency |
| ComfyUI custom nodes | Host ComfyUI version not recorded in the public receipts — `VERIFY`; 9 registered Riemann custom nodes | Image/video pipeline integration; workflow validation | `PRIVATE-PHASES13-15/outputs/validation/metrics/metric_verification_report.json` (pillar_4): 6/6 workflows valid across both the UI v0.4 and API workflow formats; 9 registered Riemann nodes | `hardware-benchmarked` |
| Lean 4 (via elan) | 4.36.0 | Kernel-checking the public Lean 4 proof slice (`sample/RiemannWorldProofs.lean`) | `sh sample/check.sh` and `TOOLCHAIN.md`; the script output is the receipt | See `sample/check.sh` output and `TOOLCHAIN.md` |
| macOS (darwin) | Exact OS build not recorded in the public receipts — `VERIFY` | Host operating system for the full suite and backend comparisons | `PRIVATE-PHASES13-15/outputs/validation/recheck.log` records the platform as `darwin`; `benchmark-metal.log` | `hardware-benchmarked` |
| Metal / MPS backend | Version follows the host OS and PyTorch build — `VERIFY` | Backend parity benchmark against the reference path | `PRIVATE-PHASES13-15/outputs/validation/benchmark-metal.log`: depth 5.2e-8, rgb 5.4e-7, normals_enu 2.0e-6, opacity 2.4e-7, classification delta 0 | `hardware-benchmarked` |
| AI assistant (large language model based coding assistant) | Exact product and model version not recorded in the public receipts — `VERIFY` (record it before journal submission if a venue requires it) | Drafting and editing text, document structure and code scaffolding | This file | Disclosed; non-author and non-inventor |
| OpenCC conversion dictionaries (`TSPhrases`, `TSCharacters`, `TWPhrasesRev`, `TWVariants`) | Fetched 2026-12-25 from the OpenCC repository master branch; Apache-2.0 — `VERIFY` (pin a release tag before journal submission) | Character and phrase conversion of the Traditional Chinese companion source into the Simplified Chinese edition | `paper/main-zh-Hans.tex`, `scripts/convert_zh_hans.py`, `docs/ZH-HANS-EDITION.md` | Build tool; the dictionaries are fetched at run time and are not redistributed |
| Shell and verification utilities (`sh`, `python3`, `sha256sum` / `shasum`, `git`, optional `ots`) | Environment-dependent | Hashing, manifest generation, artifact verification and optional notarization | `scripts/notarize_hashes.sh`, `scripts/verify_artifacts.py`, `SHA256SUMS` | Tooling; absent optional tools are reported as skipped, never as performed |

## 3. Scope notes and non-claims

- **No tool is listed as evidenced unless a receipt or public script supports it.** Where a receipt records only the platform, a version is marked `VERIFY` rather than guessed.
- **Point-in-time receipts.** The 290-test receipt was recorded on 2026-12-15 and is one point-in-time observation. It must not be presented as certifying the current candidate tree; a fresh full-suite run is required before publication. Other test logs in the private trees are separate and are never conflated with the 290-test receipt.
- **Receipt paths.** Private receipts are cited in sanitized form as `PRIVATE-PHASES13-15/outputs/validation/…`; their SHA-256 digests are listed in `SHA256SUMS`. The private source trees themselves are not published.
- **No claims beyond the receipts.** This disclosure does not claim a newly pretrained base text-to-video foundation model, a production factor-graph LiDAR-inertial SLAM replacement, a trimmed parametric or NURBS CAD kernel, native MLX diffusion inference, a deployed Isaac Sim integration, or a device driver. The Lean proof slice is a public slice only and contains no private engine code.
- **Not legal advice.** This file is a factual disclosure. Legal and patent questions are addressed in the legal files and are for review by a registered patent agent or attorney.

## 4. How this file is maintained

- **One row per tool or resource.** A tool is added or changed only together with the receipt or public script that evidences it; otherwise it is not listed as evidenced.
- **`VERIFY` rather than guess.** If a version cannot be confirmed from a public receipt, the cell says `VERIFY` and stays that way until the author confirms it.
- **Updated per release.** Before each release, the author reviews this file against the current receipts, updates versions and tier notes, and records the review date at the top. Changes are tracked in the repository git history.
- **Sanitized paths only.** Edits keep the `PRIVATE-CORE/…` and `PRIVATE-PHASES13-15/…` convention and never introduce absolute filesystem paths, hostnames, ports, credentials or private dataset/model identifiers.
- **Human sign-off.** The human author of record reviews and approves every revision; the AI assistant may help draft edits but is not an author of this file.
