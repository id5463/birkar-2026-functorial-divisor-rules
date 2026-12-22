# Current handoff

## Completed in bootstrap

- Fixed PaperLib pin: `v4.37.0` (`Lean v4.37.0`, mathlib `v4.37.0`, TauCeti `v4.37.0`).
- Fixed source: Birkar `arXiv:2612.25799v1`, TeX SHA-256 `86968f3406101cd1ce31e4add109f28aac5e1a88b1943267f26e0b25f9cba11f`.
- LaTeX environment inventory indexed: **82** non-layout items
  (all environment-type closed counts are in `paper-map.json` stats and `docs/SourceMap.md`).
- **Lean formalized count: 0 paper items.** `Basic.lean` only proves preliminary `Φ_c` and
  `v t^d` helper lemmas (5 audited declarations), not paper theorem environments.

## Next exact targets

1. Workers build exact Core definitions (`Φ_c` data structure, `NumericalData` constraints,
   relative Mumford/MCl interfaces, `S_{Ξ'}` membership data) and the jet/cokernel numerical
   lemmas (`r_{d,m}`, `c_{d,m}`, Wronskian multiplicity and rank).
2. Each worker uses its own branch/worktree and cloud CI only. Never use `pwsh` where broken.
3. Prioritize interfaces needed by the companion research on the origin-free `deg A = 3`
   Hessian / second jet rule `R_2(L)` (paper lines 2968–3030 and Wronskian corollary lines 6858–6896).
