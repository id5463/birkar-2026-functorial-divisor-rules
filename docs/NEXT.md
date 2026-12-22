# Current handoff (`paper-map` schema v2)

## Completed and verified on `main`

- PaperLib pin: `v4.37.0` (`Lean v4.37.0`, mathlib `v4.37.0`, TauCeti `v4.37.0`), `lake-manifest.json` committed.
- PaperLib unified lazy cache fetch + `lake build` on GitHub Actions (~5.5 min total PR CI including cache fetch).
- Strict three-axiom audit on every module under `Papers/` (`axiom-audit v0.1.2` pinned commit, allowlist
  `propext,Classical.choice,Quot.sound`) plus `Audit.lean` `#print axioms` verification.
- TeX SHA-256: `86968f3406101cd1ce31e4add109f28aac5e1a88b1943267f26e0b25f9cba11f` (arXiv nonexclusive-distrib license, raw source never committed).
- `paper-map.json` upgraded to **schema v2**: full disjoint line partition of the entire body
  (lines `110..7427`, 7318 lines, 6705 non-comment lines, 100% line coverage proven in CI).
  This supersedes v1's mixed 82-item environment count (which mixed 61 theorem-like environments with
  21 non-theorem containers and missed prose definitions).

## Current separated progress (machine-checked in CI)

- Theorems proved (`theorem_env` only): `0 / 61`
- Definitions formalized (definition units): `0 / 134`
- Equations proved (equation units): `0 / 403`
- Connective prose reviewed (reviewed, not theorems): `0`


`Basic.lean` currently provides only 5 preliminary `Φ_c` / `v t^d` helper lemmas (not a `theorem_env`).
See `docs/SourceMap.md` for exact counter definitions and `paper-map.json` for all 1307 units.

## Active wave-1 workers (branches, zero overlap on root files)

1. Worker JetNumerics (`worker/jet-numerics`): `r_{d,m}, c_{d,m}`, Wronskian multiplicity and char-0
   nonvanishing algebra, `r_{1,2}=3`, `c_{1,2}=3`, genus-1 `ℓ²` (and `ℓ²=9` for `ℓ=3`), plane-cubic
   vanishing sequence `(0,1,n)` multiplicity values.
2. Worker TargetCore (`worker/target-core`): `prose` definitions from lines 735–1068 (`Φ_c`, `c/c' ∈ ℤ_{≥0}`,
   polarised minimal models, families, stable minimal models and `S_{Ξ'}` membership predicates,
   functorial divisor rules) plus `v t^d` and `Γ'`/`σ'` volume polynomial transformations.
3. Worker CokernelAlgebra (`worker/cokernel-algebra`): §4 determinant / maximal minor / Fitting ideal
   `Fitt_0 = (det)` / ideal base-change / diagonal cokernel algebra (PR #3).

Paper-owner integrates green worker PRs via separate `integration/*` branches: syncs
`proof-manifest.json`, updates only `paper-map.json` `units` progress fields plus the four
machine-checked metric files (`scripts/verify_repo.py` verifies consistency), confirms integration
PR CI is green, and merges into `main`. `in_progress` vs `proved`/`formalized` boundaries are strict.
