# Source environment inventory

This file is generated from the arXiv `2612.25799v1` LaTeX source. CI downloads the
source tarball into temporary storage, checks the TeX SHA-256, re-runs
`scripts/paper_inventory.py`, and verifies exact item hashes. Raw LaTeX is never
committed to this repository.

- TeX SHA-256: `86968f3406101cd1ce31e4add109f28aac5e1a88b1943267f26e0b25f9cba11f`
- Lines: `7429`
- Tracked non-layout environments: `82`
- Items with `\label`: `57`
- Currently mapped to Lean declarations: `0` (initial bootstrap)

The machine-readable authoritative list is `paper-map.json`; progress must update
item status only when corresponding Lean declarations compile and pass cloud audit.

| Environment | Closed count |
|---|---:|
| `CD` | 2 |
| `abstract` | 1 |
| `aligned` | 11 |
| `array` | 5 |
| `center` | 1 |
| `constr` | 1 |
| `cor` | 9 |
| `document` | 1 |
| `enumerate` | 23 |
| `equation` | 16 |
| `exa` | 4 |
| `itemize` | 27 |
| `lem` | 8 |
| `pmatrix` | 6 |
| `proof` | 49 |
| `prop` | 21 |
| `rem` | 5 |
| `tabular` | 1 |
| `thebibliography` | 1 |
| `thm` | 13 |
