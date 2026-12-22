# Source environment inventory

This file summarizes the machine-readable inventory generated from the arXiv `2612.25799v1` LaTeX
source (`canonical-marking-modular-compactification-12.tex`, 7429 lines). Raw LaTeX is never committed.

- Authoritative machine-readable file: `paper-map.json`.
- CI downloads the arXiv source tarball into temporary storage, checks the TeX SHA-256
  (`tex_sha256` in `paper-map.json`), re-runs `scripts/paper_inventory.py`, and verifies the immutable
  projection (`source_items_sha256`: `id`, `env`, `label`, `start_line`, `end_line`, `raw_sha256`)
  and exact item `id` sequence.
- Mutable progress fields (`status`, `lean_declarations`, `worker`, `cloud_run_url`, `axiom_footprint`)
  are tracked separately from immutable source identity and protected by honesty invariants in
  `scripts/verify_repo.py`.
- Two distinct counts are always reported separately:
  1. Indexed non-layout environment count: **82** (100% of non-layout environments captured by parser;
     includes `thm` 13, `prop` 21, `lem` 8, `cor` 9, `constr` 1, `rem` 5, `exa` 4, plus `aligned` 11,
     `pmatrix` 6, `CD` 2, `abstract` 1, `thebibliography` 1).
  2. Fully formalized paper environment count (`status == "proved"`): see `paper-map.json`
     `stats.proved_count` (initially **0** at bootstrap). Partially covered environments have
     `status == "in_progress"`.
- Prose definitions (not inside LaTeX theorem environments, e.g. `r_{d,m}`, `c_{d,m}`, `Φ_c`, `Ξ`,
  `Ξ'`, `S_{Ξ'}`, polarised/stable minimal models, functorial divisor rules) are tracked separately in
  `paper-map.json` under `prose_blocks`.
