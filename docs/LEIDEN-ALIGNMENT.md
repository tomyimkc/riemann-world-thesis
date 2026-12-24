> **NOT LEGAL ADVICE.** This file is technical and strategic preparation for review by a registered patent agent or attorney. It is not legal advice and does not create an attorney–client relationship. `VERIFY` every legal conclusion, fee, deadline and eligibility point with qualified counsel before relying on it.

# Leiden Declaration Alignment

**Author of record:** Kin Cheong Yim (嚴健鏘), Independent Researcher, Hong Kong · ORCID [0009-0005-9520-0033](https://orcid.org/0009-0005-9520-0033)
**Repository:** `tomyimkc/riemann-world-thesis` · **Version:** 1.0.0 · **Date:** 2026-12-24

## 1. Purpose and status of this file

This file records the author's own commitments for the Riemann-World™ public verification repository, stated with reference to the **Leiden Declaration on Artificial Intelligence and Mathematics** (June 2026). The Declaration addresses mathematics research; Riemann-World™ is an engineering and computer-science programme. The author adopts the principles below voluntarily and states each commitment in the author's own words.

The author is not a member of the Declaration's working group, and nothing in this file implies endorsement by, or affiliation with, the Declaration or its working group.

## 2. Canonical source (verified)

The canonical citation below was checked on 2026-12-24 against the Zenodo record (published 2 June 2026, version v1) and the arXiv HTML (v2, 30 September 2026). Quotations in section 3 are taken verbatim from the arXiv v2 HTML.

```text
Leiden Declaration on Artificial Intelligence and Mathematics (June 2026).
Zenodo. https://doi.org/10.5281/zenodo.20302944
arXiv:2609.35334 (v2, 30 September 2026). https://arxiv.org/abs/2609.35334
Can be signed (ORCID-authenticated) at https://leidendeclaration.ai
```

## 3. Declaration text relied on, and the author's commitments

### 3.1 Human authorship and accountability

The Declaration's Preamble ("About our values", item 2) states:

> "Results are attributable to specific authors who take credit for their discovery and assume responsibility for their correctness."

Recommendation 04 for individual mathematicians ("Retain the responsibility for correctness") states:

> "When automated techniques are employed in published mathematical research, the responsibility for the correctness and adequacy of the arguments and results, as well as for the completeness and accuracy of citations to relevant prior work, remains exclusively with the human authors."

Recommendation 05 ("Affirm the humanity of authorship") states:

> "Credit and responsibility continue to belong to humans within the mathematical community and should not be given to automated systems. Artificial intelligence may obscure, but does not replace, the collective human labor behind a result."

**Author's commitment.** The sole author of record is the human named above. The author takes credit for, and full responsibility for the correctness and adequacy of, every published theorem, benchmark, table and claim, and for the completeness and accuracy of citations. Automated tools receive no authorship credit.

### 3.2 Tool disclosure

Recommendation 01 for individual mathematicians ("Disclose tool use") states:

> "Transparently disclose the use of automated tools, including large language models, machine learning systems, proof assistants, and other mathematical software. Include a “Tool and computational resource disclosure” section in your papers; many journals, publishers, and professional organizations have already developed guidelines for this, and though the precise form of such a section will necessarily evolve, we encourage authors to live up to the spirit reflected in the UNESCO Recommendation on Open Science and the FAIR principles."

**Author's commitment.** The repository includes a dedicated "Tool and computational resource disclosure" at `docs/TOOL-DISCLOSURE.md`. It lists the tools evidenced by the receipts (for example pytest 9.2.0, Python 3.12.13, PyTorch, ComfyUI custom nodes, Lean 4.36.0 via elan, and macOS/darwin), and it discloses the AI assistant used to draft text. The AI assistant is not an author or inventor. The disclosure is revised whenever a tool, version or receipt changes.

### 3.3 Independent verifiability and open science

The Declaration's Preamble ("About our values", item 3) states:

> "Mathematical arguments are regarded as transparent and subject to independent verification. They may be extremely long or difficult, but in principle no proprietary knowledge or equipment should be required to understand them."

Recommendation 03 ("Adhere to principles of open science") states:

> "The international open science movement aims to make scientific research transparent and accessible to all. As mathematical research becomes more reliant on data and software, adhere to principles of open science."

Recommendation 02 ("Support the needs of reviewing") states:

> "Make it easier for your peers to review your work by disclosing tool use, giving precise and complete references to previous results, and providing formal proofs where feasible and appropriate."

**Author's commitment.** The public repository is designed so that the reader can inspect and re-run what is claimed: a self-contained Lean 4 proof slice (`sample/RiemannWorldProofs.lean`, checked by `sh sample/check.sh`), read-only verifier scripts (`verifier/`, `scripts/verify_artifacts.py`), `SHA256SUMS` over private receipts, `EVIDENCE-TO-CLAIM-MATRIX.md` binding each claim to its evidence tier, and `FAILURE-SHOWCASE.md` recording negative and falsified results. The author is candid about the boundary: the private production engine (`PRIVATE-CORE/…`, `PRIVATE-PHASES13-15/…`) is withheld as a trade secret and only SHA-256 digests and redacted receipts are published. The published formal statements are self-contained; anything that cannot be independently checked from public material is labelled `candidate` or identified as a private receipt rather than presented as verified. Where an evidence tier is stated, it is limited to what a receipt supports (`formally-proved`, `hardware-benchmarked`, `visually-verified` or `candidate`).

### 3.4 Proper attribution

Recommendation 06 ("Put effort into proper attribution") states:

> "The known limitations of automated tools in properly attributing ideas create a corresponding obligation for proactive effort to find and credit the sources that made a new result possible. Where a satisfactory attribution is not possible, state this explicitly in the publication."

**Author's commitment.** Prior work, third-party tools and their versions are cited in `docs/TOOL-DISCLOSURE.md` and in the monograph. Where a claim is derived from a private receipt, the receipt path (in sanitized form) and hash are identified so the claim can be traced. Where attribution cannot be established or a receipt cannot be located, the author states this explicitly rather than guessing; unverified items are tiered `candidate`.

### 3.5 No AI inventor or author

**Author's commitment.** No AI system is named as an author, contributor in the authorship sense, inventor or co-inventor of any material in this repository or of any invention disclosed in it. Any patent filing by the author will name only the human inventor(s); the requirements for inventorship and the scope of the disclosure are legal questions to be confirmed with counsel (`VERIFY`). Tools are disclosed as tools.

## 4. Summary table

| Declaration reference | Principle (short) | Where the author's commitment is recorded |
| :-- | :-- | :-- |
| Preamble, values item 2; Rec. 04; Rec. 05 | Authorship, correctness and responsibility belong to the human authors | This file §3.1, §3.5; `docs/TOOL-DISCLOSURE.md` |
| Rec. 01 | Disclose tool use; include a tool and computational resource disclosure | `docs/TOOL-DISCLOSURE.md` |
| Rec. 02 | Support reviewing with precise references and formal proofs where feasible | `sample/`, `verifier/`, `EVIDENCE-TO-CLAIM-MATRIX.md`, `FAILURE-SHOWCASE.md`, `SHA256SUMS` |
| Rec. 03; Preamble, values item 3 | Open science; transparency; independent verification | `PUBLIC-VS-PRIVATE-PARTITION.md`, `scripts/verify_artifacts.py`, `sh sample/check.sh` |
| Rec. 06 | Proactive effort toward proper attribution; state gaps explicitly | §3.4; `docs/TOOL-DISCLOSURE.md`; `FAILURE-SHOWCASE.md` |

## 5. Signature status — VERIFY BEFORE PUBLICATION

`VERIFY BEFORE PUBLICATION`: if the author has signed the Declaration at <https://leidendeclaration.ai> (signature is ORCID-authenticated), record the signing date and the evidence of the signature here before publication. No signature is asserted in this draft, and this file records alignment only; it does not claim that the author is a signatory.

## 6. Not legal advice

This file records voluntary research-integrity commitments. It is technical and strategic preparation for review by a registered patent agent or attorney and is **not legal advice**.
