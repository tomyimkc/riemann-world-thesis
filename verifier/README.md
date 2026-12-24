# Riemann-World™ — public verifier slice

Small, read-only, deterministic, dependency-free validators that let reviewers
re-check the published equations and data contracts of **Riemann-World™**
without receiving any private source code.

Everything here is an **independent re-implementation** written in pure Python
standard library. It is **not** the production engine, was not ported from it,
and does not reproduce the private benchmark receipts.

---

## Requirements

- Python 3 (tested with Python 3.15.2).
- No third-party packages: `numpy`, `torch`, `jsonschema` and OpenEXR libraries are **not** imported or required.
- No network access. All scripts are read-only with respect to the repository; `--selftest` modes work entirely in memory.

---

## Files

| File | Purpose |
| :--- | :--- |
| `riemann_world_verifier.py` | Deterministic numerical checks of the published equations (Pillars 1–5) with one receipt table and a SHA-256 receipt hash. |
| `exr_aov_header_check.py` | Read-only OpenEXR v2 header validator for 32-bit float Metric AOV channels. No OpenEXR library required. |
| `world_state_snapshot.schema.json` | Minimal JSON Schema (draft 2020-12) for a synthetic `WorldStateSnapshot`. |
| `validate_snapshot.py` | Pure-stdlib validator for the schema above (subset interpreter + cross-field semantic checks). |
| `README.md` | This file. |

---

## How to run

From the repository root:

```sh
# 1. Published-equation verifier (prints one receipt table; exit 0 iff all checks pass)
python3 verifier/riemann_world_verifier.py

# 2. OpenEXR AOV header checker (self-test in memory, then a real file)
python3 verifier/exr_aov_header_check.py --selftest
python3 verifier/exr_aov_header_check.py --file scene.exr

# 3. WorldStateSnapshot schema validator (self-test, then a real file)
python3 verifier/validate_snapshot.py --selftest
python3 verifier/validate_snapshot.py --print-example > snapshot.json
python3 verifier/validate_snapshot.py snapshot.json
```

Exit codes:

- `riemann_world_verifier.py`: `0` if every check passes, `1` otherwise.
- `exr_aov_header_check.py`: `0` valid / self-test passed, `1` invalid, `2` I/O error or usage.
- `validate_snapshot.py`: `0` valid / self-test passed, `1` invalid, `2` I/O, JSON or schema error.

### Receipt hash (stability check)

`riemann_world_verifier.py` is deterministic: no wall clock, no OS randomness,
only explicit fixed-seed SplitMix64 streams (fixed seeds are hex constants in
the source). It prints a receipt body followed by:

```text
receipt_sha256: <hex>
```

where the hash is SHA-256 over the UTF-8, LF-terminated receipt body. Two
consecutive runs print the identical body and the identical hash, so reviewers
can compare a single hash without diffing the whole table.

---

## What each script checks

### 1. `riemann_world_verifier.py`

1. **Radial contraction** `φ_{r0}` with `r0 = 25 m`:
   seam value `‖φ(d·r0)‖ = 1`, strict monotonicity of the radial profile on a
   dense sampled radius grid, explicit-inverse round trips in both directions
   (`x → u → x` and `u → x → u`), bounded image norm (`< 2`, open ball
   `B_2(0)`), and numerical `C¹` seam agreement (left and right difference
   quotients at `r0` both converge to `1/r0`).
2. **Mixed-precision fidelity**: a hand-written IEEE binary16 round-to-nearest-even
   encoder and a bfloat16 truncation (top 16 bits of the binary32 view, via
   `struct`), cross-checked against `struct`'s binary16 format. It measures the
   positional error of the contracted chart stored in float16 (inverse-mapped
   in float64) against a float64 reference for points inside `r0 = 25 m`, and
   the error of raw ECEF-scale coordinates (`R⊕ = 6.378e6 m`, nominal sphere,
   synthetic origin) truncated to bfloat16. Both RMS values are reported in
   millimetres.
3. **SPD / Gram mechanism**: for a seeded SPD `Σ = L Lᵀ` and a full-rank `J`,
   verifies `J Σ Jᵀ` is symmetric positive-definite (pure-Python Cholesky and
   Jacobi eigenvalue check), and demonstrates the failure the Log-Cholesky /
   AIRM design avoids. See the honesty note below about convexity.
4. **Cayley step and hyperboloid**: builds skew-symmetric `A = B − Bᵀ`, forms
   `U = (I − ½ΔtA)⁻¹(I + ½ΔtA)` by pure-Python Gaussian elimination with
   partial pivoting, checks `UᵀU ≈ I`, applies 100 steps in float64 and reports
   the maximum relative norm drift `|‖y‖ − ‖z‖| / ‖z‖`. Also verifies the
   Minkowski hyperboloid invariant `−x₀² + ‖x_s‖² = −K` on `L_K^32` (including
   after a Lorentz boost).
5. **Projective core**: verifies the horizon-ratio depth invariance
   (`Z_i / Z_j = dv_j / dv_i` with `dv = v − v_h = f_y h / Z`) and that it
   survives a vertical crop/shift (and rescale) of the image, plus the
   collinear off-axis frustum equivalence
   `K_roi · R = S_crop · K_master · R` for an explicitly built shifted/resampled
   crop, with explicit `3×3` matrices and projected pixel agreement.

It prints a receipt with `PASS`/`FAIL` per check, an overall verdict, and the
receipt hash, and exits non-zero if any check fails.

#### Honesty notes on `riemann_world_verifier.py`

- These are independent re-implementations: the FP16 and BF16 magnitudes
  measured here **need not reproduce the private benchmark receipts**
  numerically. For example, on a nominal spherical Earth with truncation
  toward zero, raw bfloat16 ECEF error is tens of kilometres RMS, and the
  contracted FP16 error on a uniform ball is a few millimetres RMS; the
  private receipts used their own sampling and ECEF construction. The point
  checked here is the qualitative mechanism (millimetre-scale contracted
  chart versus kilometre-scale raw BF16 ECEF), not equality with any receipt.
- **SPD convexity**: the cone of SPD matrices is convex, so a *convex*
  Euclidean blend `(1−t)A + tB`, `t ∈ [0,1]`, of two SPD matrices always
  stays SPD. The verifier states this explicitly and checks it. The loss of
  positive-definiteness shown is for naive Euclidean **extrapolation** beyond
  the segment (for example temporal overshoot), where Cholesky fails with a
  non-positive pivot; the AIRM geodesic midpoint is shown staying SPD.
- **Cayley drift**: exact Euclidean norm conservation for skew-symmetric `A`
  is an algebraic theorem. The measured drift is float64 finite-precision
  drift only (and the finite-precision measurement is what is reported).
- The identity `K_roi R = S_crop K_master R` holds for a collinear shifted /
  resampled crop of the master frustum (same optical centre). It does **not**
  assert equivalence for a changed optical axis (tilt or shift-lens).
- The checks here verify the algebra and numerical identities only; they are
  not a substitute for the private `hardware-benchmarked` or
  `visually-verified` receipts referenced in the thesis.

### 2. `exr_aov_header_check.py`

Read-only validator for single-part OpenEXR v2 image headers (scanline or
tiled). It reads only the header; pixel data is never decoded.

- Parses the magic number `0x01312f76`, the version field (must be 2), and the
  version flag bits (`TILED`, `LONG_NAMES`, `NON_IMAGE`, `MULTI_PART`); unknown
  reserved flag bits are rejected, and deep (`NON_IMAGE`) or multi-part files
  are rejected as outside this header-check slice.
- Walks the attribute list (name, type name, size, body) until its terminating
  empty name; rejects truncated bodies, negative or oversized attribute sizes,
  duplicate attributes and non-ASCII names.
- Checks the eight standard attributes (`channels`, `compression`,
  `dataWindow`, `displayWindow`, `lineOrder`, `pixelAspectRatio`,
  `screenWindowCenter`, `screenWindowWidth`) for presence, type and size.
- Verifies that the required AOV channels are present, declared **FLOAT**
  (32-bit, pixel type 2) and sampled `1×1`. Default required set:
  `R, G, B, A, Z, metric_depth` (override with `--require A,B,...`).
- Checks `dataWindow` / `displayWindow` sanity: ordered bounds, non-empty,
  bounded dimensions, `dataWindow` contained in `displayWindow`; checks the
  `TILED` flag against the `tiles` (`tiledesc`) attribute; checks `lineOrder`,
  `pixelAspectRatio`, `screenWindowWidth`, `screenWindowCenter`; checks an
  optional `type` attribute for internal contradictions.
- **Bit-exact round-tripping**: rejects anything in the header that would
  contradict bit-exact 32-bit float round-tripping — compression codes that
  are lossy for FLOAT (`PXR24`, `B44`, `B44A`, `DWAA`, `DWAB`) or unknown,
  non-zero `dwaCompressionLevel`, subsampled required AOVs, non-FLOAT required
  AOVs, and malformed window/flag declarations.

`--selftest` builds minimal in-memory headers (one valid plus deliberately
malformed ones: bad magic, HALF-typed required AOV, lossy DWAA compression,
inverted data window, missing required AOV) and checks that each is accepted
or rejected as expected.

### 3. `world_state_snapshot.schema.json` and `validate_snapshot.py`

The schema is a minimal **JSON Schema draft 2020-12** document for a synthetic
benchmark snapshot. Top-level required keys (unknown keys rejected):

| Key | Meaning |
| :--- | :--- |
| `schema_version` | const `"1.0.0"` |
| `timestamp` | RFC 3339 UTC string (validated as a real calendar instant) |
| `frame_id` | synthetic frame id `frame-NNNNNN` |
| `charts` | 1–32 charts, each with `id` (`C01`…), anchor latitude / longitude / height and contraction radius `r0_m > 0` |
| `camera` | intrinsics: `model` enum (`pinhole`, `pinhole_off_axis`), `width_px`, `height_px`, `fx_px`, `fy_px`, `cx_px`, `cy_px` |
| `actors` | 0–7 synthetic actors only: `actor_id` matching `^S0[1-7]$`, `synthetic: true`, optional `height_m`, optional 3-vector `position_m` |
| `gaussian_count` | integer in `[0, 100000000]` |
| `provenance` | `generator`, `license` (fixed non-commercial licence name), `citation` (must start with the author and work name), `orcid` (`0009-0005-9520-0033`), `doi` (`10.5281/zenodo.25604108`; the pre-mint placeholder is still accepted), `contains_private_data: false` |

`validate_snapshot.py` reads the sibling schema file and interprets only the
keyword subset the schema uses: `type`, `const`, `enum`, `required`,
`properties`, `additionalProperties` (false or schema), `items`, `minItems`,
`maxItems`, `minimum`, `maximum`, `exclusiveMinimum`, `exclusiveMaximum`,
`pattern`, `minLength`, `maxLength` and local `$ref` JSON Pointers. Any other
validation keyword raises an error instead of being ignored. On top of the
schema it applies cross-field checks: unique chart ids, unique actor ids,
calendar-valid timestamp, and a principal point inside twice the image bounds.

`--selftest` validates one in-memory valid example (accepted) and 27 in-memory
invalid mutations (each rejected) covering missing/unknown keys, wrong types,
range violations, enums, regex patterns, unknown-key policy, cardinality,
non-finite numbers and the semantic checks.

---

## What this directory explicitly does NOT verify

- **Not the production engine.** These files are independent re-implementations
  of the published equations and contracts, not a port of any private code, and
  they do not certify any private implementation.
- **Not the private benchmark receipts.** No number printed here is the private
  `hardware-benchmarked` receipt figure. In particular, the FP16 / BF16
  magnitudes are independent measurements and may differ.
- **No GPU / CUDA / MPS / tensor-core execution, no timing or latency**, no
  memory or throughput claims.
- **EXR header checker scope**: it validates headers only. It does not decode
  pixel payloads, does not verify that stored floats actually round-trip
  bit-exactly (it only rejects headers that contradict such a round-trip), and
  does not support deep or multi-part EXR files.
- **Snapshot schema scope**: the JSON Schema file is a minimal subset; the
  validator interprets only the subset listed above and does not claim full
  JSON Schema draft 2020-12 conformance (no remote `$ref`, no `format`
  assertion, no unevaluated/conditional keywords).
- **No claims about**: a newly pretrained base video foundation model, a
  production factor-graph LiDAR-inertial SLAM replacement, a trimmed parametric
  or NURBS CAD kernel, a deployed simulator integration, a device driver, 4K
  render output, perceptual quality, navigation safety, or field sensor
  registration. Open-loop navigation is not presented as safe, and field
  sensor registration is not presented as verified.
- **No legal, patent or licensing conclusion.** This is a technical
  verification slice, not legal advice.

---

## Sanitization

- Actor identifiers are synthetic only (`S01`–`S07`); no real individuals.
- No absolute local filesystem paths, hostnames, ports, API keys or tokens, and
  no private dataset or model identifiers appear in these files or in their
  default output.
- Examples use a synthetic anchor location and a synthetic camera rig.

---

## Licence

These files are part of the **Verification Sample** and are provided under the
**Evaluation & Non-Commercial Academic Attribution License, version 1.0**
(see `../LICENSE-VERIFICATION-SAMPLE.md`).

**Evaluation and non-commercial academic use only.** Commercial use requires a
separate written licence from the author; the commercial-licence document is
held outside this academic package and is not part of it. The production
engine remains private and is not licensed here.

Any use, publication, thesis, report, benchmark or derived work must prominently
cite:

```text
Kin Cheong Yim (嚴健鏘), Riemann-World™, Version 1.0.0 (2026),
DOI: 10.5281/zenodo.25604108, ORCID: 0009-0005-9520-0033,
https://github.com/tomyimkc/riemann-world-thesis
```

The DOI `10.5281/zenodo.25604108` is the version DOI for release v1.0.0; the concept
DOI is `10.5281/zenodo.25603599`. Riemann-World™ is a trademark of Kin Cheong Yim; the trademark
policy is held outside this academic package and is not part of it.

## `geodetic_ablation.py`

Computes the four-way geodetic precision ablation that separates FP64 origin subtraction
from the radial contraction: raw ECEF-scale bfloat16, plain ENU in float16, plain ENU in
float32, and the contracted chart in float16 inverted back to metres, at 0.5 m to 50 km.
It prints a deterministic receipt hash. Run with `python3 verifier/geodetic_ablation.py`.
Like the other scripts it is an independent re-implementation of the published equations,
not the production engine, and its numbers need not reproduce the private receipts.

## `plot_geodetic_ablation.py`

Writes Figure 2.1 of the monograph, `paper/fig_2_1_geodetic_ablation.pdf`: the four-way
ablation on log-log axes, 3-D RMS positional error in millimetres against distance. It
re-derives the ablation table from the helpers of `geodetic_ablation.py`, formats it exactly
as that script does, and refuses to write the figure unless the SHA-256 of that table text
equals the published `M-46` receipt, so the figure cannot drift from the receipt it
illustrates. Standard library only, deterministic, no network and no plotting dependency:
the figure is written directly as a single-page PDF, so the bytes are reproducible. Run with
`python3 verifier/plot_geodetic_ablation.py [output.pdf]`.
