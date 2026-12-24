# Riemann-World™ — Monograph Outline (seven chapters)

**Author of record:** Kin Cheong Yim (嚴健鏘) · `tomyimkc` · Independent Researcher, Hong Kong · ORCID `0009-0005-9520-0033`
**Repository:** `tomyimkc/riemann-world-thesis` · **Release:** `v1.0.0` · **Date:** 2026-12-24
**DOI:** `10.5281/zenodo.25604108` *(version DOI for v1.0.0; concept DOI `10.5281/zenodo.25603599`)*
**Licence of this document:** CC BY 4.0 (see `LICENSE-THESIS.md`); the proof and verifier code is under a separate non-commercial evaluation licence.

> **Framing rule (non-negotiable).** Every claim carries an evidence tier — `formally-proved`, `hardware-benchmarked`, `visually-verified`, `candidate` — and an explicit scope boundary. Claim identifiers (`M-01`, `F-15`, `U-01`, `N-07`, …) resolve in `EVIDENCE-TO-CLAIM-MATRIX.md`.
>
> **What this work is not.** It is not a foundational generative world model. Photorealistic synthesis comes from external pretrained video and image models; the native on-manifold model is scoped as architectural validation only. Chapter 1 defines the two regimes and forbids mixing their metrics.

---

## Title options

1. **Riemann-World™: A Formally Verified Geometric Substrate and Runtime Consistency Gate for 3D-Cached World Models** *(recommended — states what it is and what it is not)*
2. **Mixed-Precision Riemannian Coordinates, Provenance-Gated Scale Lock and Machine-Checked Invariants for Geospatial World Models**
3. **From Planetary Coordinates to Millimetre Contact: A Verified Substrate for 3D-Cached World Models and Digital Twins**
4. **Riemann-World™ — 黎曼世界：面向三維快取世界模型的已驗證幾何基底與運行期一致性閘門** *(bilingual variant)*

---

## Abstract (English)

Riemann-World™ is a formally verified geometric substrate and runtime projective consistency gate for 3D-cached world models and geospatial digital twins. It is not a foundational generative world model: photorealistic appearance comes from external pretrained models, and this work supplies the coordinates, the collision solids, the provenance discipline and the runtime gate that keep such a loop metric. Two hardware facts motivate it. Sixteen-bit neural backbones quantise Earth-centred coordinates at kilometre scale, and Euclidean updates of Gaussian covariances leave the positive-definite cone. We separate the two remedies that a single headline figure conflates: exact FP64 origin subtraction into a local East-North-Up frame, which removes the planetary-scale error, and a C¹ radial contraction into a bounded ball, which bounds tensor magnitude, prevents low-precision overflow, and matches mantissa allocation to optical disparity. A four-way ablation shows the contraction changes precision at 10 m by only 4.6% against plain FP16 East-North-Up coordinates, and that plain coordinates are better beyond 26 m in a single chart. Covariances are evolved by affine-invariant geodesics on the symmetric positive-definite manifold and pushed through the contraction Jacobian by congruence. Latent dynamics are integrated on a product of spheres, a 32-dimensional Lorentz hyperboloid and SE(3) actor groups, with a Cayley drift step that conserves the Euclidean norm exactly in exact arithmetic. A 32-dimensional hyperbolic scene graph compiles surfel-weighted scans into watertight B-Rep solids. A (2+1)D harmonic scale-lock pins metric depth around generative rollouts, with a provenance rule that prevents generated pixels from becoming hard metric anchors. Core continuous invariants are machine-checked in Lean 4.36.0 with zero sorry across two layers; every measured claim is bound to a hashed receipt; and the failure showcase records what the system does not do.

## 摘要（繁體中文）

Riemann-World™ 是一套面向三維快取世界模型與地理空間數位孿生的已驗證幾何基底與運行期射影一致性閘門。它並非基礎生成式世界模型：逼真外觀來自外部預訓練模型，本工作提供的是座標、碰撞實體、來源紀律與運行期閘門，使該迴路保持度量性。兩項硬體事實構成其動機：16 位元神經網路骨幹網路以公里級量化地心座標；高斯協方差的歐氏更新離開正定錐。我們將單一指標所混淆的兩項補救分開：FP64 精確原點相減至局部東-北-天座標系，消除行星级誤差；以及 C¹ 徑向收縮至有界球，限制張量量值、防止低精度溢位，並使尾數配置匹配光學視差。四向消融顯示，在 10 公尺處收縮僅比純 FP16 東-北-天座標改善 4.6%，且在單一圖幅中超過 26 公尺後純座標更佳。協方差在對稱正定流形上以仿射不變測地線演化，並經收縮雅可比以合同變換推送。潛空間動力學在球面、32 維洛倫茲雙曲面與 SE(3) 角色群的乘積流形上積分，採用 Cayley 漂移步，在精確算術下嚴格守恆歐氏範數。32 維雙曲場景圖將面元加權掃描編譯為水密 B-Rep 實體。(2+1)D 調和尺度鎖定在生成式推演周圍釘住度量深度，並以來源規則防止生成像素成為硬性度量錨點。核心連續不變量已在 Lean 4.36.0 中以零 sorry 機器檢驗；每項實測主張皆綁定雜湊收據；失敗展示記錄系統不做之事。

---

## How to read this outline

- **Equations** appear as they will in `paper/main.tex`.
- **Tables and figures** are specified, not rendered; each names the evidence rows it draws on.
- **Provenance tags** appear on every result row: `REAL_SENSOR`, `OPEN_GIS`, `EPHEMERAL_STREAM`, `SYNTHETIC_FIXTURE`. Rows with different tags are never pooled.
- **Lean material** appears in chapters only as a compact badge plus one sentence on the runtime failure it prevents. Mechanics live in §6.1 and Appendix B.
- **No unrun performance claim appears in a chapter.** The twelve pre-registered protocols are in Appendix D.

---

# Chapter 1 — Introduction, system protocol and epistemic contract

## 1.1 What this work is

A geometric substrate and runtime gate for 3D-cached world models: coordinates that survive 16-bit execution, covariances that stay positive-definite, collision solids that are watertight, and a projective gate that refuses to promote generated pixels to metric truth.

## 1.2 The mixed-precision state protocol

One table fixing the dtype of every state: FP64 for ECEF anchors and chart handoffs; FP16 for contracted coordinates inside the bounded ball; FP32 for poses, SPD factors and metric tensors; BF16 for tokens. This protocol is the spine of the monograph.

## 1.3 Two regimes, never mixed

- **Mode I — Native on-manifold model.** Product-manifold flow matching with the pullback physics, scoped strictly as *architectural validation*. Its receipts are low-resolution and short-horizon, and are reported as such.
- **Mode II — Scale-locked external foundation video.** External pretrained video and image models supply appearance inside this work's coordinate, solid and scale-lock gates.

No table in this monograph pools a Mode I figure with a Mode II figure.

## 1.4 Data provenance bitmask

Every table row and every receipt carries one of four tags: `REAL_SENSOR` (physical capture), `OPEN_GIS` (open government geospatial data), `EPHEMERAL_STREAM` (session-only third-party tiles, never persisted), `SYNTHETIC_FIXTURE` (generated). Synthetic and physical runs are never aggregated.

## 1.5 Evidence tiers and the framing rule

Reproduce the tier table from `EVIDENCE-TO-CLAIM-MATRIX.md` §1.1. The rule: *the credibility of this work rests on what it declines to claim.*

## 1.6 Explicit non-claims

**Table 1.2** — the twelve non-claims `N-01`..`N-12`, plus the regime boundary: no newly pretrained base video model, no production factor-graph SLAM, no trimmed CAD kernel, no native MLX inference, no deployed Isaac Sim integration, no device driver; open-loop navigation is not safe; field sensor registration is unverified; no 4K evidence; no real-disocclusion portal performance.

## 1.7 Comparative taxonomy

**Table 1.3** — two pages placing this work against end-to-end video-latent diffusion, 3D-cache-conditioned video loops, manifold-native latent engines, and LiDAR-visual SLAM, using a three-column template: *where prior art beats this / what this adds / what it costs*. No numeric claims.

## 1.8 Threats to validity

Pointer to §6.6. Flag the two structural threats: the private tree is not at a clean commit (`P-01`), and suite receipts are historical — the current tree is certified by the 2026-12-24 run (`T-07`).

---

# Chapter 2 — Multi-chart geodetic atlas and Riemannian 4D Gaussian surfels

## 2.1 The four-way ablation, stated first

A single headline figure conflates two independent stages. The ablation separates them.

**Table 2.1** — 3-D RMS positional error in millimetres, four representations × six distances (`M-46`, `verifier/geodetic_ablation.py`):

| Distance | raw ECEF BF16 | plain ENU FP16 | plain ENU FP32 | contracted FP16 |
| :-- | --: | --: | --: | --: |
| 0.5 m | 1.176e7 | 0.0917 | 0.000011 | 0.1089 |
| 10 m | 1.176e7 | 2.1780 | 0.000267 | 2.0825 |
| 26 m | 1.176e7 | 5.3645 | 0.000658 | 5.3733 |
| 100 m | 1.176e7 | 21.0287 | 0.002557 | 105.1076 |
| 1 km | 1.177e7 | 231.6726 | 0.018849 | 10705.6730 |
| 50 km | 9.399e6 | 10656.5834 | 1.051739 | 8.852e9 |

**What each stage buys.** FP64 origin subtraction alone removes the planetary-scale error. The contraction changes 10 m precision by 4.6%, ties at 26 m, and is worse beyond that in a single chart. Its justification is therefore *not* raw precision: it is bounded tensor magnitude inside $\lVert\mathbf{u}\rVert<2$, overflow immunity for low-precision blocks, the fixed-anchor depth encoding of §3.5, and mantissa allocation matched to optical disparity. Any sentence attributing the planetary error reduction to the contraction is wrong.

## 2.2 The contraction and its Jacobian

$$\tilde r=\frac{\lVert\mathbf{x}_{enu}\rVert}{r_0},\qquad \mathbf{u}=\begin{cases}\mathbf{x}_{enu}/r_0,&\tilde r\le 1\\(2-1/\tilde r)\,\hat{\mathbf{x}}_{enu},&\tilde r>1\end{cases}$$

with $r_0=25$ m, explicit radial inverse, and

$$J_\varphi(\mathbf{x})=\frac{f(r)}{r}I+\Bigl(\frac{f'(r)}{r^2}-\frac{f(r)}{r^3}\Bigr)\mathbf{x}\mathbf{x}^\top=\frac{f(r)}{r}\bigl(I-\hat{\mathbf{x}}\hat{\mathbf{x}}^\top\bigr)+f'(r)\hat{\mathbf{x}}\hat{\mathbf{x}}^\top$$

**Badge** `[formally-proved | F-15 | propext, Classical.choice, Quot.sound]` — the map is C¹ but **not** C² across the seam $\lVert\mathbf{x}\rVert=r_0$, which matters because second-order pullback derivatives see a bounded jump there.

## 2.3 Chart handoffs and birth-chart anchoring

Handoffs every $0.5\,r_0$. A splat retains its birth-chart FP64 origin, so re-quantisation across handoffs does not accumulate. State the condition explicitly: sub-2 mm per-axis FP16 RMS holds **within the active near-field workspace** and is transported across long trajectories by FP64-anchored handoffs, never as a single-chart claim to 50 km.

## 2.4 Log-Cholesky, affine-invariant evolution, congruence pushforward

$$\Sigma=L L^\top,\quad L_{ii}=\exp(d_i),\quad \Sigma(t)=\exp_{\Sigma_0}(tV),\quad \tilde\Sigma=J_\varphi(\boldsymbol\mu)\,\Sigma\,J_\varphi(\boldsymbol\mu)^\top$$

**Badges** `[F-18]` log-Cholesky bijection onto the positive-definite cone; `[F-10]` congruence preserves positive-definiteness; `[F-19]` the affine-invariant curve starts at $\Sigma_0$ with derivative $V$ and is congruence-equivariant.

## 2.5 Surfel flattening and wide-field ingestion

Surfel flattening against the SDF, Kannala-Brandt fisheye and equirectangular 3DGUT ingestion. **Provenance:** ARKit and RGB-D are `REAL_SENSOR`; synthetic bundles are `SYNTHETIC_FIXTURE` and are never pooled with them.

## 2.6 Results

**Table 2.2** — handoff and corridor summary (`M-05`..`M-10`), each row provenance-tagged.
**Table 2.3** — representation precision and the cache-identity control (`M-01`..`M-04`, `M-16`, `M-17`, `M-45`).
**Figure 2.1** — positional error versus distance, four series, log-log, written by `verifier/plot_geodetic_ablation.py` from the M-46 receipt (`paper/fig_2_1_geodetic_ablation.pdf`).

## 2.7 Scope and non-claims

The handoff figure is representation precision only (`M-05`). Corridor clearance is a two-run range (`M-07`). The geodesic cost ratio is a cost comparison, not navigation quality (`M-09`). Single-chart FP16 fails beyond the workspace radius by design (`M-04`).

---

# Chapter 3 — Lorentz scene graphs, sharded reverse-CAD and physical barriers

## 3.1 The spatial-only hyperboloid

$$\mathcal{L}_K^{n}=\bigl\{\mathbf{x}\in\mathbb{R}^{n+1}:-x_0^2+\lVert\mathbf{x}_s\rVert^2=-K,\ x_0>0\bigr\},\qquad x_0=\sqrt{\lVert\mathbf{x}_s\rVert^2+K}$$

The spatial-only representation is used so that BF16 execution cannot divide by zero at a Poincaré-ball boundary.

## 3.2 Hierarchy and entailment cones

Five levels, `Region → Block/Road → Building/Terrain → Object → Functional Part`. **Badge** `[F-20]` — the hyperboloid is a metric space with the `arcosh` distance, and the entailment cones form a preorder on the domain $\kappa\le\lVert\mathbf{x}_s\rVert$, where the half-aperture is defined. The domain restriction is mandatory, not convenient.

## 3.3 Planarity-weighted Scan-to-CAD and sharding

$$w_i=1-\frac{\sigma_{min}}{\sigma_{max}}$$

Compilation into sharded B-Rep scripts. **Scope:** solidification is restricted to planar and cylindrical shells and rigid props; freeform and organic surfaces stay in the 4DGS plus voxel-SDF representation. The sharding rule and the native compiler are withheld.

## 3.4 Differentiable barriers

The $6\times6$ barrier tensor and analytical CSG SDF overlays, kept `jvp`-safe.

## 3.5 Fixed-anchor depth encoding

$$I=1-0.5\,u(z)$$

Measured 0.000000 mm horizon shift over a 15 m to 5,000 m jump (`M-19`, `SYNTHETIC_FIXTURE`).

## 3.6 Results

**Table 3.1** — scene-graph and stage gates (`M-24`, `M-25`, `M-26`), provenance-tagged, with the 60.84 mm temporal TAE published alongside the hole-reduction figure.

## 3.7 Scope and non-claims

The stage gate is one configuration, not general CAD quality. Thin-wall and arched-portal fidelity is not claimed: the portal receipt leaves p99 at 733.95 mm and 2,226.875 mm (`M-30`).

---

# Chapter 4 — Product-manifold latent flow matching and non-harmonic encodings

## 4.1 The product manifold and the objective

$$\mathcal{M}=\bigl(\mathbb{S}^{D_{vis}-1}\bigr)^4\times\mathcal{L}_K^{32}\times\mathrm{SE}(3)^K,\qquad z_t=\exp_{z_0}\!\bigl(t\log_{z_0}(z_1)\bigr),\quad u_t=\frac{1}{1-t}\log_{z_t}(z_1)$$

**Badge** `[F-21]` — the componentwise trajectory identity on the sphere (away from the antipodal cut locus), the hyperboloid (no restriction) and SO(3) as a left-trivialised body velocity for rotation angle below π.

## 4.2 Cayley drift, and what unitarity does not bound

$$A=B-B^\top,\qquad U(\Delta t)=\Bigl(I-\tfrac12\Delta tA\Bigr)^{-1}\Bigl(I+\tfrac12\Delta tA\Bigr)$$

**Badges** `[F-11]` unitary, `[F-17]` k-step closure in SO(n) and the backward-error bound. **Explicit non-claim:** unitarity bounds latent vector energy, not semantic or metric drift over long rollouts. Measured drift is 1.06e-5 to 1.63e-5 over 100 steps (`M-13`) and a renormalisation step exists (`M-14`).

State the systems choice: a block-2×2 Givens parameterisation of the skew generator preserves exact unitarity in $\mathcal{O}(D)$ arithmetic against $\mathcal{O}(D^3)$ for a dense solve. **Status:** design claim, not a receipt in this package.

## 4.3 The positional encoding, de-conjectured

The frequency table is the first 16 zeta zero ordinates normalised by the first, concatenated with $\ln p_k$ for the first 16 primes. **Both halves are public mathematics.**

**Historical provenance, not a claim.** The zeta half originates from the Montgomery–Odlyzko programme, which is asymptotic, conditional on the Riemann Hypothesis, and silent about a finite table. **This monograph makes no GUE or random-matrix claim**, and no claim about the linear independence of the ordinates, which is open. The provenance remark sits outside the evidence tiers (`U-18`).

**What is claimed and proved** (`F-14`): the logarithms of the primes are linearly independent over $\mathbb{Q}$; a two-log-prime rotary encoding is injective where power-of-two Fourier features are periodic; and the separable axial-floor identity explains the measured 0.72–0.76 sidelobe floor from the 0.2003 diagonal peak.

**A disclosed defect.** The combined table is not uniformly separated — minimum gap 0.013669 against 0.105042 inside the zeta half — so no clustering claim is made (`FAILURE-SHOWCASE.md` §23).

## 4.4 Pullback physics and the C¹ boundary

Forward-mode `jvp` pullback of the physical metric at $O(1)$ Jacobian memory. **Scope:** the pulled-back object is positive semi-definite in general, not a Riemannian metric. The C¹-not-C² seam of §2.2 is exactly the regularity boundary this regulariser sees.

## 4.5 Results

**Table 4.1** — sidelobes, diagonal and axial (`M-11`, `M-12`).
**Table 4.2** — Cayley drift and energy (`M-13`, `M-14`).

## 4.6 Scope and non-claims

Mode I receipts are short-horizon and low-resolution; they validate architecture, not visual quality. Mode II appearance comes from external models and is gated by Chapter 5, never presented as native synthesis.

---

# Chapter 5 — Spatiotemporal scale-lock, off-axis frustums and gated consolidation

## 5.1 The Sim(3) ambiguity and the harmonic lock

$$\mathbf{X}\sim sR\mathbf{X}+\mathbf{t},\qquad \rho_\delta(r)=\begin{cases}r^2/2,&|r|\le\delta\\\delta(|r|-\delta/2),&|r|>\delta\end{cases},\qquad \nabla^2_{(x,y,t)}s=0$$

**Table 5.1** — Huber scale-lock with anchor statistics (`M-20`, `M-21`): the pinned 1.0673 mm figure must be published with the anchor MAE 477.75 m and RMSE 2,183.70 m.

## 5.2 Provenance-masked boundary conditions

Only `REAL_SENSOR` and watertight B-Rep depths enter the Dirichlet pin set. Generated fill carries a provenance bit and may never become a hard metric anchor. When anchor coverage falls below threshold the gate abstains rather than passing.

## 5.3 Off-axis collinear frustums

$$K_{roi}R_{w2c}=S_{crop}K_{master}R_{w2c}$$

**Badge** `[F-16]` — depth invariance under a rotation, ROI-to-master ray correspondence, the level-sensor vanishing-point theorem, and the **negative** result that shifting $c_y$ does not remove a finite vertical vanishing point on a pitched camera. The rectification homography that does is described, not claimed.

## 5.4 The tri-state consistency gate

`accepted / rejected / abstain`. Abstain is a first-class outcome, not a failure to decide.

## 5.5 Results

**Table 5.2** — metric dimension gates (`M-18`, `M-19`, `M-22`, `M-23`), provenance-tagged, at the stated 192×128 resolution.

## 5.6 Scope and non-claims

No 4K result. No real-disocclusion portal performance. No unpinned monocular comparator. The metric gate is 192×128 and is never described otherwise.

---

# Chapter 6 — Verification trust boundary, empirical ablations and falsification

## 6.1 The trust boundary and the specification-to-float gap *(four pages)*

What the kernel guarantees and what it does not: two Lean 4.36.0 layers, zero `sorry`, every declaration audited to `propext`, `Classical.choice` and `Quot.sound`. The five trust assumptions a reviewer should apply — statement fidelity, model fidelity, code-to-Lean translation, transitive axiom checks, kernel and sandbox integrity — and how this package addresses each. The specification-to-float gap: exact rational results versus IEEE-754 execution, and the differential harness that measures it.

## 6.2 Model, data and compute accounting

**Table 6.1** — parameter counts, frozen-backbone identity, dataset volume and splits, device-hours. **Status: incomplete in this package**; the fields that cannot be filled without the private engine are marked, not estimated.

## 6.3 Component ablations, split by provenance

Ablations are reported per provenance tag, never pooled. Synthetic fixtures and physical captures appear in separate blocks.

## 6.4 Long-horizon drift and multi-actor isolation

Latent norm conservation is not rollout fidelity. Report revisit error, temporal alignment error and splat growth across windows, with the provenance-gated consolidation compared against the ungated variant.

## 6.5 Failure showcase

Pointer to `FAILURE-SHOWCASE.md`. **Table 6.2** summarises the ledger: the published Jacobian error and its machine-checked correction; the frequency-table near-collision; the strawman geodetic baseline; the unresolved portal tail; the cache-identity PSNR; axial sidelobes; calibration ambiguity; and the receipt-versus-tree gap.

## 6.6 Threats to validity

Point-in-time receipts; counts across runs not comparable; two runs and no interval; synthetic fixtures; withheld constants; and the two structural threats named in §1.8.

---

# Chapter 7 — Related work, operational scope boundaries and conclusion

## 7.1 Equation-by-equation comparison

Against end-to-end video-latent diffusion, 3D-cache-conditioned loops, manifold-native latent engines and LiDAR-visual SLAM, using the three-column template of §1.7.

## 7.2 Operational scope boundaries

Where this substrate is the right tool and where it is not: physical accuracy claims, real-time control, and any use that requires the private engine.

## 7.3 Conclusion

What is proved, what is measured, what is refused.

---

# Appendices

- **A. Notation and reference tables.**
- **B. Lean theorem ledger** — signatures, module map and the axiom audit.
- **C. Evidence-to-claim matrix** — `EVIDENCE-TO-CLAIM-MATRIX.md`.
- **D. Pre-registered protocols — not run** — the twelve manifests in `preregistration/`. **No claim in Chapters 1–7 depends on them.**

---

*Outline of the academic package. Nothing in this file is legal advice.*
