#!/usr/bin/env python3
# Rung 0: zero-CDN static HTML evidence map.
# Copyright (c) 2026 Kin Cheong Yim. All rights reserved.
# Licensed under LICENSE-VERIFICATION-SAMPLE.md (Non-Commercial Evaluation).
"""Build docs/evidence-map.html from verifier/claims_registry.json."""
from __future__ import annotations

import html
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    reg = json.loads((ROOT / "verifier" / "claims_registry.json").read_text(encoding="utf-8"))
    rows = []
    for c in reg.get("claims", []):
        rows.append(
            "<tr>"
            f"<td><code>{html.escape(c['id'])}</code></td>"
            f"<td><span class='tier tier-{html.escape(c['tier'])}'>{html.escape(c['tier'])}</span></td>"
            f"<td><code>{html.escape(str(c['literal']))}</code></td>"
            f"<td><code>{html.escape(c.get('receipt_sha256_prefix', 'Lean kernel'))}</code></td>"
            f"<td>{html.escape(c['scope_boundary'])}</td>"
            "</tr>"
        )
    page = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Riemann-World - Rung 0 public evidence map</title>
<style>
  body { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; margin: 2rem auto; max-width: 1080px; padding: 0 1rem; color: #1a1a1a; line-height: 1.45; }
  table { width: 100%; border-collapse: collapse; margin-top: 1.25rem; font-size: 0.92rem; }
  th, td { border: 1px solid #d0d7de; padding: 0.55rem 0.7rem; text-align: left; vertical-align: top; }
  th { background: #f6f8fa; }
  .tier { display: inline-block; padding: 0.12rem 0.45rem; border-radius: 4px; font-weight: 600; font-size: 0.8rem; }
  .tier-formally-proved { background: #dafbe1; color: #116329; }
  .tier-hardware-benchmarked { background: #ddf4ff; color: #0550ae; }
  .tier-visually-verified { background: #fff8c5; color: #7d4e00; }
  .tier-candidate { background: #ffebe9; color: #a40e26; }
</style>
</head>
<body>
<h1>Riemann-World - Rung 0 verification and evidence map</h1>
<p><strong>Positioning:</strong> a formally verified geometric substrate and runtime projective
consistency gate for 3D-cached world models. Every claim carries a tier and an explicit scope
boundary; the twelve unrun protocols stay <code>candidate</code> in Appendix D.</p>
<p><strong>Funnel:</strong> Rung 0 (this static map) -&gt; Rung 1 (<code>make verify-fast</code>)
-&gt; Rung 2 (<code>make verify-full</code>, 207 theorems + 88 lemmas = 295 declarations, zero
<code>sorry</code>).</p>
<table>
  <thead><tr><th>Claim ID</th><th>Tier</th><th>Verified value</th><th>Receipt / oracle</th><th>Scope boundary</th></tr></thead>
  <tbody>__ROWS__</tbody>
</table>
<p><small>Prose and documentation: CC BY 4.0 (<code>LICENSE-THESIS.md</code>). Lean and verifier
sample: non-commercial evaluation (<code>LICENSE-VERIFICATION-SAMPLE.md</code>). No external
requests: enforced by the Content-Security-Policy above.</small></p>
</body>
</html>
""".replace("__ROWS__", "".join(rows))
    out = ROOT / "docs" / "evidence-map.html"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(page, encoding="utf-8")
    print(f"wrote {out.relative_to(ROOT)} ({len(page.encode('utf-8'))} bytes, {len(rows)} claims)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
