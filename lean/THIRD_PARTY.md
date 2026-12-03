# Third-party code in this repository

| Path | Source | Licence | Changes |
|---|---|---|---|
| `PrimeNumberTheoremAnd/**/*.lean` (62 modules) | https://github.com/AlexKontorovich/PrimeNumberTheoremAnd @ `a4fb6989b07e9c76b511807ae93e33e25b820e9b` | Apache-2.0 (`PrimeNumberTheoremAnd/LICENSE`, copied from upstream) | no source-content changes; this Windows checkout uses CRLF. The upstream hashes in `PrimeNumberTheoremAnd/UPSTREAM.md` use LF normalization; `assembly-manifest.json` records the release files' raw-byte hashes. |

The copyright and licence headers of these files are unchanged. `PrimeNumberTheoremAnd/UPSTREAM.md` was written for
this repository; it is not an upstream file.

Lake dependency (not in this repository): Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (tag `v4.35.0`)
and its dependencies, as pinned in `lake-manifest.json`.

The source selection was obtained through Andrew V. Sutherland's
`schoenfeld-rh-lean` repository at commit
`0e52d7b1a83fb548f6395546828a923a2e3d9627`. Its original `NOTICE`,
`LICENSE`, and README are retained. The historical upstream notice also
mentions `SchoenfeldRH/Converse/PsiBigO.lean`; that file and the unrelated
Schoenfeld equivalence theorem are not in this release's import closure.
The exact 225-module closure is listed in `assembly-manifest.json`.

The 163 modules marked `own: true` are the Paper A development and generated
aggregate modules, not statements that Sutherland or the PNTAnd authors
proved Paper A. The upstream Apache license and notices cover reused code
as indicated by those sources. This source assembly does not choose a new
publication license for the Paper A manuscript or newly written additions.

The preserved upstream README describes that upstream project's history;
its checker claims and historical comparisons do not describe additional
checks performed on this release. Paper A's actual checks are recorded
under `audit/`.
