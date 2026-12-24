> **NOT LEGAL ADVICE.** This file is technical and strategic preparation for review by a registered patent agent or attorney. It is not legal advice and does not create an attorney–client relationship. `VERIFY` every legal conclusion, fee, deadline and eligibility point with qualified counsel before relying on it.

# Riemann-World™ Verification Sample — Evaluation & Non-Commercial Academic Attribution License (v1.0)

- **License name:** Evaluation & Non-Commercial Academic Attribution License, version 1.0
- **Copyright:** © 2026 Kin Cheong Yim (嚴健鏘), Independent Researcher, Hong Kong · ORCID [0009-0005-9520-0033](https://orcid.org/0009-0005-9520-0033)
- **Applies to:** the Verification Sample defined in section 1
- **Version:** 1.0.0 · **Release date:** 2026-12-24
- **Public repository:** `tomyimkc/riemann-world-thesis`

## 1. Scope — what is the "Verification Sample"

"Verification Sample" means the following files in the public repository `tomyimkc/riemann-world-thesis`, together with any file that expressly states it is distributed under this license:

- `sample/` — the Lean 4 formal proof slice, including `sample/RiemannWorldProofs.lean` and `sample/check.sh`;
- `verifier/` — the small read-only validators and schemas, including `verifier/riemann_world_verifier.py`, `verifier/exr_aov_header_check.py`, `verifier/world_state_snapshot.schema.json` and `verifier/validate_snapshot.py`;
- `scripts/verify_artifacts.py` and `scripts/notarize_hashes.sh`;
- any associated sample data that a file in those directories explicitly marks as covered.

This license does **not** apply to the monograph, reports, documentation or site content (licensed under CC BY 4.0 in `LICENSE-THESIS.md`), to the trademarks (Riemann-World™, Sculta™ and LRFM World Twin™), or to the private production engine. **This license is not a licence to the private engine.** Nothing in this license grants any right to access, use, copy or reverse engineer `PRIVATE-CORE/…`, `PRIVATE-PHASES13-15/…`, any private source file, model weight, calibration procedure, heuristic, dataset or other withheld material.

## 2. Grant

Subject to Your strict compliance with every condition in this license, the Author grants You a limited, non-exclusive, non-transferable, revocable, royalty-free license to use, copy, modify and execute the Verification Sample **solely for Non-Commercial Academic Use**.

No other rights are granted. In particular, no right is granted to distribute, publish, sublicense, sell or otherwise make available modified versions of the Verification Sample, and no right is granted for any commercial purpose. All rights not expressly granted are reserved by the Author.

## 3. Conditions

### 3.1 Non-commercial use only

"Non-Commercial Academic Use" means research, teaching, study, or academic evaluation carried out by an individual or a non-profit academic institution, not primarily intended for or directed toward commercial advantage or monetary compensation.

Without limiting that definition, the following are **not** Non-Commercial Academic Use and are not licensed: use by or for a company, studio, enterprise, startup, consultancy or government production programme; use in paid production, paid research, paid consulting or a paid service; incorporation into a commercial product, SDK, API, platform or SaaS offering; use to deliver a commercial benchmark, certification or evaluation service; or any use that a reasonable person would understand to be directed toward commercial gain. Commercial use requires a separate written licence from the Author; the commercial licensing documents are held outside the academic package and are not part of it.

### 3.2 Mandatory citation (author + DOI + ORCID)

Any use, publication, preprint, thesis, report, presentation, benchmark, modified version, or work derived from the Verification Sample must prominently cite:

```text
Kin Cheong Yim (嚴健鏘), Riemann-World™, Version 1.0.0 (2026), DOI: 10.5281/zenodo.XXXXXXX (PLACEHOLDER), ORCID: 0009-0005-9520-0033, https://github.com/tomyimkc/riemann-world-thesis
```

The citation must include the author's name, the title, the DOI, the ORCID, and the repository URL. Where a bibliography is used, the citation must appear in it; where no bibliography is used, it must appear in a clearly visible acknowledgements or attribution section. The DOI `10.5281/zenodo.XXXXXXX` is a placeholder to be replaced by the minted DOI at release, together with the full citation string in `LICENSE-THESIS.md` section 4. Failure to cite as required is a breach of this license and constitutes "Uncredited Copying" (the academic attribution and patent pledge is held outside the academic package and is not part of it).

### 3.3 No redistribution of modified versions

You may not distribute, publish, publish as a fork, share publicly, or otherwise make available any modified, adapted, translated, refactored or extended version of the Verification Sample without the Author's prior written permission. You may not remove or alter any copyright, license or attribution notice. You may redistribute an unmodified copy only for Non-Commercial Academic Use, provided it is accompanied by this license, the copyright notice and the citation required by section 3.2.

### 3.4 No reverse engineering of the private engine

The Verification Sample is a public proof and evaluation slice. You may not decompile, disassemble, probe, extract, reconstruct, or attempt to circumvent any withheld component; attempt to derive or recreate the private production engine or any component referred to as `PRIVATE-CORE/…` or `PRIVATE-PHASES13-15/…`; or use the Verification Sample, its outputs, its proofs or its hashes to infer or obtain withheld implementation secrets. No license or right is granted to any private material.

### 3.5 No use to train competing models

You may not use the Verification Sample, in whole or in part, or any output, proof, benchmark notice or derivative of it, to train, fine-tune, distill, calibrate, benchmark for training, or otherwise develop any machine-learning model, dataset, or software that competes with, substitutes for, or replicates the functionality of Riemann-World™ or the private production engine, nor to create training data or evaluation data for any such model, dataset or software. Automated ingestion of the Verification Sample for model training is prohibited.

### 3.6 No endorsement, no sublicensing, no branding

You may not sublicense, rent, lease, sell, assign or otherwise transfer any of the rights granted under this license. You may not use the marks Riemann-World™, Sculta™ or LRFM World Twin™ except as permitted by the Author in writing (the trademark policy is held outside the academic package and is not part of it), and you may not use the Verification Sample in a way that suggests the Author endorses or is affiliated with You or Your use.

### 3.7 Lawful use

You will not use the Verification Sample in violation of applicable law, and You will comply with the attribution and non-commercial conditions of this license at all times.

## 4. Reservation of rights; no patent, trademark or private-engine licence

The Author reserves all rights not expressly granted in this license. This license grants copyright permissions in the Verification Sample only. It grants **no** patent licence, **no** trademark licence, **no** trade-secret licence, and **no** licence to the private production engine (`PRIVATE-CORE/…`, `PRIVATE-PHASES13-15/…`). Where a Conditional Academic Patent Non-Assertion Covenant is in effect (Mode 2; that instrument is held outside the academic package and is not part of it), that covenant is separate, subject to its own terms, and is likewise not a licence to the private engine. All commercial use requires a separate written licence from the Author; the commercial licensing documents are held outside the academic package and are not part of it.

## 5. No warranty

> The Verification Sample is provided "as is", without warranty of any kind, express or implied, including without limitation any implied warranties of merchantability, fitness for a particular purpose, title and non-infringement. The author makes no warranty that the Verification Sample is complete, accurate, error-free, or suitable for any purpose, or that any proof, validator or benchmark notice reflects any particular state of any private codebase. To the maximum extent permitted by applicable law, the author shall not be liable for any direct, indirect, incidental, special, consequential or other damages arising out of or in connection with the Verification Sample or this license. You use the Verification Sample at your own risk.

## 6. Term and termination on breach

This license is effective from the date You first use the Verification Sample and continues until terminated. This license **terminates automatically and immediately** upon any breach of its conditions, including any commercial use, any redistribution of a modified version, any reverse engineering, any use to train competing models, or any failure to cite as required by section 3.2. In addition, the Author may terminate this license by written notice for breach. Upon termination You must immediately stop all use of the Verification Sample and destroy all copies and modified versions in Your possession or control. Sections 3.2, 3.3, 3.4, 3.5, 4, 5, 7 and 8 survive termination. Nothing in this section limits any other remedy available to the Author.

## 7. Governing law, enforcement and general terms — TO BE REVIEWED BY COUNSEL

The following clauses are deliberately left for counsel and are **not** final terms of this draft:

- **Governing law and jurisdiction:** `TO BE REVIEWED BY COUNSEL`.
- **Enforcement, remedies, notice and dispute resolution:** `TO BE REVIEWED BY COUNSEL`.
- **Severability and entire agreement:** `TO BE REVIEWED BY COUNSEL`.
- **Consumer, employment, export-control and sanctions compliance:** `TO BE REVIEWED BY COUNSEL` (`VERIFY` applicable law and eligibility).

## 8. Contact and versioning

Permissions, commercial licensing enquiries and notices under this license: via the public repository issue tracker <https://github.com/tomyimkc/riemann-world-thesis/issues> or **[LICENSING-CONTACT-PLACEHOLDER — to be supplied by the author before release]**.

This is version 1.0 of the Evaluation & Non-Commercial Academic Attribution License, released with repository version 1.0.0 on 2026-12-24. The Author may publish updated versions of this license for future releases; the version accompanying the copy You received governs that copy.
