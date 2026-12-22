# Worker JetNumerics report

Author: **Worker JetNumerics** (independent Lean 4 chapter proof worker under `paper-owner`).

- Branch: `worker/jet-numerics`
- Pull request: https://github.com/id5463/birkar-2026-functorial-divisor-rules/pull/4 (`#4`)
- Code-verified head commit at time of writing: `b6dfe0688b47fbc3c88dab51cf1fb28057c0b0d3` (green code CI run: https://github.com/id5463/birkar-2026-functorial-divisor-rules/actions/runs/50993297113)
- Final branch head after adding this report: see PR #4 head SHA and its green `Lean Paper CI` status check (this report commit only adds `docs/workers/JetNumerics.md` and triggers its own full PR CI run; paper-owner merges the final green head).
- `paper-map.json` schema: **2.0.0** (latest `origin/main` `d426e6d98f4db270b27e8747f23eca403f8b5eef` merged into this branch via merge commit `92ed3d6f8399e63594242158a0573f64b81e42fb`; includes CokernelAlgebra integration PR #7 and the latest non-writer reviewer policy in `scripts/source_partition.py`). Legacy v1 IDs from the original task prompt are cross-referenced below.

## 1. Scope, ownership, and proof-integrity compliance

Files created/modified by this worker (no other paths touched):
- `Papers/arxiv_2612_25799/JetNumerics.lean` (new, flat under `Papers/arxiv_2612_25799/`)
- `Papers/arxiv_2612_25799/JetNumericsWronskian.lean` (new, flat)
- `Papers/arxiv_2612_25799/JetNumericsExamples.lean` (new, flat)
- `docs/workers/JetNumerics.md` (this report)

- Untouched root/managed files: `Basic.lean`, `Audit.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `paper-map.json`, `proof-manifest.json`, `inventory-summary.json`, `formalization.yaml`, `scripts/*`, `.github/workflows/*`, root `README.md`, root `AGENTS.md`, `docs/NEXT.md`, `docs/SourceMap.md`, and other workers files.
- **All Lean builds and audits ran on GitHub Actions only.** Locally only Python arithmetic verification, text checks, `git`, and `gh` were executed (zero local `lake` / `lean` invocations; zero `pwsh` calls).
- Zero unfinished proof placeholders, zero custom assumptions, zero `megatheorem` usage, zero `native_decide` (`Lean.ofReduceBool`). All declarations pass strict `axiom-audit` with allowlist exactly `{propext, Classical.choice, Quot.sound}`.
- Source `.tex` / `.pdf` files were read locally for reference only and are never committed. Repo code is original MITNC-1.0 work.
- Every numerical identity was pre-checked with Python (`math.comb`, `fractions.Fraction`, small determinants) before Lean formalization.

## 2. Cloud CI evidence (`Lean Paper CI`)

| Commit | Cloud run URL | Conclusion | Scope / notes |
|---|---|---|---|
| `4ebd4fb759a269cfacf14ba2ee06862f7c700118` | https://github.com/id5463/birkar-2026-functorial-divisor-rules/actions/runs/50988867642 | success | Batch 1 (`JetNumerics.lean` initial subset) — build + axiom-audit + verify_repo all green |
| `f41e70f960ad8c54ef6919e49866269184a0ee0f` | https://github.com/id5463/birkar-2026-functorial-divisor-rules/actions/runs/50989749491 | failure (superseded) | Intermediate build errors in new `JetNumericsWronskian` (transpose notation, Nat.cast lemmas); fixed in later commits |
| `ac25cef3091a30fa805f40b92e991cadbe5eb1ed` | https://github.com/id5463/birkar-2026-functorial-divisor-rules/actions/runs/50990914628 | failure (superseded) | Single remaining CharZero instance assumption on Taylor coefficient lemma; fixed |
| `d4141a3ce8f2f54d6c14985658bf4633869a1eb7` | https://github.com/id5463/birkar-2026-functorial-divisor-rules/actions/runs/50992285274 | failure (superseded) | Declaration order forward reference to `c_d_zero` in `JetNumerics.lean`; reordered |
| `b6dfe0688b47fbc3c88dab51cf1fb28057c0b0d3` | https://github.com/id5463/birkar-2026-functorial-divisor-rules/actions/runs/50993297113 | success | All 3 `JetNumerics*` modules (126 decls) — `lake build` green, strict 3-axiom `axiom-audit` green, `Audit.lean` + `verify_repo.py` green (`WORKER_EXTRA_MODULES_JSON` emitted) |

Verified green stages on the final runs: `lake build` via `lean-action` (all three `JetNumerics*` modules built by glob `Papers.arxiv_2612_25799.+`), strict `axiom-audit v0.1.2` (`--allow propext,Classical.choice,Quot.sound --root Papers.arxiv_2612_25799 --modules-from Papers`), `Audit.lean` `#print axioms`, and `scripts/verify_repo.py` (schema 2.0.0 partition checks + `MANIFEST_AND_FORBIDDEN_TOKEN_CHECK_OK` + `AXIOM_AUDIT_OK`).

## 3. Module table and manifest hashes (for paper-owner `proof-manifest.json` sync)

| Module | File | `def` / `theorem` count | File byte SHA-256 |
|---|---|---:|---|
| `Papers.arxiv_2612_25799.JetNumerics` | `Papers/arxiv_2612_25799/JetNumerics.lean` | 47 | `a43ed4ce6764561d365e2cc0a82c6aa2eaf57a88c28b5a6651f0e1cd3ed8a390` |
| `Papers.arxiv_2612_25799.JetNumericsWronskian` | `Papers/arxiv_2612_25799/JetNumericsWronskian.lean` | 46 | `4028c6215f65df5d7e5f0bb1bcc9fc0ac8e2097ac669428f8ab8a609e5f1e0d7` |
| `Papers.arxiv_2612_25799.JetNumericsExamples` | `Papers/arxiv_2612_25799/JetNumericsExamples.lean` | 33 | `8a749c77444004edeae3cb8e5044b0053e2939ed9be574b01dba0f7baa4860b1` |

`WORKER_EXTRA_MODULES_JSON` (computed on final committed bytes; also printed by CI step 6):

```json
{
  "Papers/arxiv_2612_25799/JetNumerics.lean": "a43ed4ce6764561d365e2cc0a82c6aa2eaf57a88c28b5a6651f0e1cd3ed8a390",
  "Papers/arxiv_2612_25799/JetNumericsExamples.lean": "8a749c77444004edeae3cb8e5044b0053e2939ed9be574b01dba0f7baa4860b1",
  "Papers/arxiv_2612_25799/JetNumericsWronskian.lean": "4028c6215f65df5d7e5f0bb1bcc9fc0ac8e2097ac669428f8ab8a609e5f1e0d7"
}
```

## 4. Coverage against `paper-map.json` schema 2.0.0 `units`

### 4.0 Separated metric summary (schema 2.0.0 rules)

We strictly obey the schema-2 separated counters and `scripts/source_partition.py` `validate_units_policy`:
- **`theorems_proved` (`theorem_env`, total 61): this PR alone proves 0 of 61 full theorem-like environments.** Every `theorem_env` unit mapped below must remain `status: "in_progress"` with partial `lean_declarations` (never `proved`).
- **`definitions_formalized` (`content_kind = definition`, total 134): 2 units have their complete definition content covered by real `def`s** and are candidates for `status: "formalized"`: `display_block:363` and `display_block:2632` (both state exactly `r_{d,m} := binom(d+m,d)` and `c_{d,m} := binom(d+m,d+1)`, defined by `r` and `c`). Per policy these require `lean_declarations` and `cloud_run_url` (paper-owner fills from green run).
- **`equations_proved` (`content_kind = equation`, total 403): 3 pure algebraic display-equation units have their entire equation statement proved** and are candidates for `status: "proved"`:
  1. `display_block:4733` (lines 4733–4735): `sum_{i=1}^m binom(d+i-1, d) = c_{d,m}` — proved verbatim by `sum_Icc_one_paper_form` (over `Finset.Icc 1 m`) and in 0-based form by `sum_range_choose_eq_c`.
  2. `display_block:6436` (lines 6436–6442): `q_{d,m} = r_{d,m} - c_{d,m} = ((d+1-m)/(d+1)) binom(d+m,d)` — proved over `Q` (where the fraction lives) by `q_display_bundle_rat` (bundling `q_cast_rat` and `q_eq_formula_rat`); `q` is defined as integer `r - c`.
  3. `display_block:6816` (lines 6816–6821): Vandermonde binomial determinant `det(binom(a_j,i)) = prod_{i<j}(a_j-a_i) / prod_i i!` — proved for all `a : Fin n -> N` over any `[Field K] [CharZero K]` by `det_binomMat_eq_prod_div_vandermonde` (indices `i, j : Fin n`, `i < j` expressed by `j in Finset.Ioi i`, `v j = (a j : K)`).
  For all three `equation` units, `status: "proved"` additionally requires (under latest `scripts/source_partition.py` on main `d426e6d`): `cloud_run_url`, `axiom_footprint` (e.g. `["propext", "Classical.choice", "Quot.sound"]` from the green run audit), and an independent non-writer statement-faithfulness review: non-empty `reviewer` and `review_note` with `reviewer != worker` (`worker` recorded as our worker id, e.g. `JetNumerics`, and `reviewer` set by the independent reviewer such as `paper-owner`, NOT by this writer). We intentionally do NOT fabricate reviewer identities or review notes here.
- **Connective prose (`content_kind = prose_unreviewed`)**: we do not self-assign `reviewed_connective_prose` (which needs reviewer identity and `review_note`). Partial prose units are recommended `in_progress` with the proved helper `lean_declarations`, or left for reviewer workflow.
- **In-memory policy simulation performed at report-generation time (pure Python, zero repo file writes):** applying the section 6 recommendations to an in-memory copy of latest main `paper-map.json` `units` and running the current repository functions `validate_units_policy` and `compute_stats` from `scripts/source_partition.py` against local TeX PASSED all assertions and produced: `theorems_proved = 0 / 61` (unchanged from main), `theorems_in_progress = 8` (includes the 3 CokernelAlgebra `in_progress` theorem units already on main plus our 5 non-overlapping `in_progress` theorem units), `definitions_formalized = 2 / 134`, `equations_proved = 3 / 403`, `prose_connective_reviewed = 0`. All 13 target units in section 6 were verified still `unmapped` on latest main so there is zero collision with CokernelAlgebra mappings. If paper-owner applies section 6 to `paper-map.json`, `scripts/verify_repo.py` also checks the four machine-generated metric files (`README.md`, `docs/SourceMap.md`, `docs/NEXT.md`, `formalization.yaml`) which paper-owner must regenerate together.

Legacy v1 cross-reference: the prompt referred to `prose:362-366`. In schema 2.0.0 that span is split into `prose_block:362` (line 362, single word `Put`, tagged `content_kind: definition`) and `display_block:363` (lines 363–366, the actual formulas `r` and `c`). We recommend `formalized` for `display_block:363` (and `display_block:2632`), and leave `prose_block:362` (`Put`) to paper-owner/reviewer handling rather than overclaiming. Also schema 2.0.0 `end_line` includes the closing `\end{...}` line whereas `core_end_line` matches v1 statement end lines.

### 4.1 Unit-by-unit summary table (schema 2.0.0 unit IDs verified against `paper-map.json`)

| Unit `id` | `unit_type` | `content_kind` | Lines (`start`–`end`, core `core_start`–`core_end`) | Recommended status | Why / scope |
|---|---|---|---|---|---|
| `display_block:363` | `display_block` | `definition` | 363–366 (core 363–366) | `formalized` candidate | Complete definition of `r_{d,m}`, `c_{d,m}` via `def r`, `def c` |
| `display_block:2632` | `display_block` | `definition` | 2632–2636 (core 2632–2636) | `formalized` candidate | Identical `r_{d,m}`, `c_{d,m}` definition display restated in §5 via `def r`, `def c` |
| `prose_block:362` | `prose_block` | `definition` | 362–362 (core 362–362) | Leave to owner/reviewer | Line 362 is literally the word `Put`; formulas are in `display_block:363` |
| `prose_block:2637` | `prose_block` | `prose_unreviewed` | 2637–2639 (core 2637–2637) | `in_progress` (or reviewer) | States `r_{d,0}=1`, `c_{d,0}=0` (`r_d_zero`, `c_d_zero`) plus prose on following text; pure boundary values proved |
| `display_block:4733` | `display_block` | `equation` | 4733–4735 (core 4733–4735) | `proved` candidate (`equation`) | Full equation `sum_{i=1}^m binom(d+i-1,d) = c_{d,m}` proved (`sum_Icc_one_paper_form`) |
| `display_block:6436` | `display_block` | `equation` | 6436–6442 (core 6436–6442) | `proved` candidate (`equation`) | Full `q_{d,m} = r-c = ((d+1-m)/(d+1)) r` identity proved over `Q` (`q_display_bundle_rat`) |
| `display_block:6816` | `display_block` | `equation` | 6816–6821 (core 6816–6821) | `proved` candidate (`equation`) | Full binomial Vandermonde determinant quotient formula proved (`det_binomMat_eq_prod_div_vandermonde`) |
| `prose_block:4903` | `prose_block` | `prose_unreviewed` | 4903–4906 (core 4903–4905) | `in_progress` | Quotes `m r_{d,m} = (d+1)c_{d,m}` inside prose/proof end (`mul_r_eq` proves scalar identity); prose itself is connective |
| `prose_block:6443` | `prose_block` | `prose_unreviewed` | 6443–6446 (core 6443–6446) | `in_progress` | Prose lines 6443–6446 stating `q_{d,m}>0` for `m<=d`, `q_{d,d+1}=0` and geometric consequences; numeric inequalities proved, geometric jet-isomorphism consequence not proved |
| `display_block:6447` | `display_block` | `equation` | 6447–6449 (core 6447–6449) | `in_progress` (or unmapped) | Display `X = P^d, -K_X = (d+1)H` (geometric model identification, not proved here) |
| `display_block:3453` | `display_block` | `definition` | 3453–3455 (core 3453–3455) | `in_progress` | `D_m := R_m + c_{d,m}B` in `prop:3336` proof; only abstract coefficient group model `Dlin` provided, not geometric divisor definition |
| `prop:3336` | `theorem_env` | `theorem` | 3336–3401 (core 3336–3400) | `in_progress` (`theorem_env`) | Pure `D_m`/`R_m` linear coefficient identities proved; full relative jet divisor proposition open |
| `prop:4446` | `theorem_env` | `theorem` | 4446–4467 (core 4446–4466) | `in_progress` (`theorem_env`) | Only numerical `q` vanishing criterion proved; projective space jet morphism statements open |
| `exa:6471` | `theorem_env` | `theorem` | 6471–6536 (core 6471–6535) | `in_progress` (`theorem_env`) | Del Pezzo binomial/coefficient arithmetic proved; surface geometry open |
| `lem:6725` | `theorem_env` | `theorem` | 6725–6754 (core 6725–6753) | `in_progress` (`theorem_env`) | Wronskian pure algebraic core proved; curve geometry and `R_m` divisor identification open |
| `cor:6858` | `theorem_env` | `theorem` | 6858–6884 (core 6858–6883) | `in_progress` (`theorem_env`) | Fibre degree and genus-one `ell^2` arithmetic proved; relative family geometry/flatness open |
| `lem:4655` | `theorem_env` | `theorem` | 4655–4692 (core 4655–4691) | Not claimed by this worker | Only proof-local equation unit `display_block:4733` proved; main lemma untouched (owner of `lem:4655` decides) |
| `prop:4847` | `theorem_env` | `theorem` | 4847–4869 (core 4847–4868) | Not claimed by this worker | Only scalar identity `mul_r_eq` from its proof (`prose_block:4903`) proved; main proposition untouched |

### 4.2 Detailed environment coverage (full vs partial, with missing geometric content)

#### `lem:6725` (`lem-wronskian`, lines 6725–6754; `core_end_line` 6753) — `in_progress` (partial algebraic core complete)
- Prompt item: vanishing sequence bounds, multiplicity sum formula (line 6748–6752 / `eq-wronskian-multiplicity`), Wronskian degree formula `(m+1)(deg A + m(g-1))` (lines 6735–6736, 6850–6854), and characteristic-zero Wronskian nonvanishing / Vandermonde / row-scaling / Taylor algebra (lines 6794–6843).
- What is proved (all in `JetNumericsWronskian.lean` unless noted):
  - `i <= a i` from `StrictMono` on `N -> N` and `Fin (m+1) -> N` (`le_of_strictMono_nat`, `fin_val_le_of_strictMono`).
  - Natural `tsub` multiplicity sum `sum (a i - i) = sum a_i - sum i` via `Finset.sum_tsub_distrib` (`wronskianMultiplicity_eq_sub`, `wronskianMultiplicityFin_eq_sub`, defs `wronskianMultiplicity`, `wronskianMultiplicityFin`) and untruncated integer sum versions (`sum_wronskianMultiplicity_int`, `sum_fin_wronskianMultiplicity_int`).
  - Curve binomial values `r_one`, `two_mul_c_one`, `c_one_eq_div` (in `JetNumerics.lean`) and integer/rational degree identities `wronskian_degree_int`, `wronskian_degree_rat` plus `deg : V ->+ Q` hom versions `deg_Rlin_rat`, `deg_Rlin_curve_formula` using `Rlin` from `JetNumerics.lean`.
  - Char-0 matrix nonvanishing and exact determinant formulas for `binomMat` and `descMat` under strictly increasing `a` (`descFact`, `descMat`, `binomMat`, `det_descMat`, `det_descMat_ne_zero_of_injective`, `det_descMat_ne_zero_of_strictMono`, `injective_cast_strictMono`, `binomMat_eq_rowScale_descMat`, `det_binomMat_eq_prod_inv_fact_mul_vandermonde`, `det_binomMat_eq_vandermonde_prod`, `det_binomMat_eq_prod_div_vandermonde`, `prod_inv_factorial_ne_zero`, `det_binomMat_ne_zero_of_strictMono`).
  - General row scaling `scaleRows = diagonal d * M` (`scaleRows_apply`, `det_scaleRows`, `det_scaleRows_ne_zero_iff`, `det_invFact_scaleRows_ne_zero_iff`) giving `det (jetMat f z) != 0 <-> det (wronskianMat f z) != 0` (`wronskianMat`, `jetMat`, `jetMat_entry`, `det_jetMat_ne_zero_iff_det_wronskianMat`).
  - Taylor / iterate-derivative bridge (`factorial_mul_taylor_coeff` holds over any field without CharZero; `taylor_coeff_eq_inv_factorial_mul_deriv` and `jetMat_entry_eq_taylor_coeff` under `[Field K] [CharZero K]`, identifying `jetMat` entries with `(f_j.taylor z).coeff i`).
- What is NOT proved (so `lem:6725` is `in_progress`, NOT `proved`):
  1. Existence of a polarised curve basis `s_0,...,s_m` of `H^0(X,A)` with vanishing sequence `a_0 < ... < a_m` and basis-independence of `a_i(x)` (filtration argument lines 6757–6762).
  2. Formal completion/local parameter identifications `completed local ring O_{X,x} = k[[z]]` and principal-parts module `k[[z_1,z_2]]/(z_2-z_1)^{m+1}` (lines 6767–6793).
  3. Power-series leading-term manipulation in `k((z))` with higher-order terms `b_j z^{a_j} + O(z)` and `z`-adic valuation order computation `ord_z(det)` (lines 6807–6831): our determinant theorem is the exact constant/leading binomial matrix factor, not the full Laurent series determinant identity.
  4. Geometric generic invertibility of `j_A^{[m]}` (`m`-jet stability of `X, A`) and equality of `R_m(X,A)` with the Wronskian divisor (`mult_x R_m` via determinant line bundle / Fitting divisor theory from `prop:3336`).

#### `cor:6858` (`cor-relative-wronskians`, lines 6858–6884; `core_end_line` 6883) — `in_progress`
- Proved pure numerical conclusions: degree `(m+1)(ell + m(g-1))` (integer, rational, and `deg` hom forms), genus-one `m + 1 = ell` giving `m = ell - 1` (`genus_one_m_eq_pred`, `genus_one_m_eq_pred_int`) and degree `ell^2` (`wronskian_degree_genus_one_int`, `wronskian_degree_genus_one_rat`, `wronskian_rc_degree_genus_one_int`, `genus_one_degree_sq_nat`), and concrete `ell = 3` (`m = 2`, `r_{1,2}=3`, `c_{1,2}=3`, `R_2 = 3A + 3K`, `deg R_2 = 9 = 3^2`) via `r_one_two`, `c_one_two`, `coeff_pair_one_two`, `Rlin_one_two`, `wronskian_genus_one_ell_three_int`, `wronskian_genus_one_ell_three_rat`, `genus_one_ell_three_R2_degree`, `curve_R2_coeff_and_degree`.
- Not proved: smooth projective relative family `p : X -> T` setup, local freeness/base-change hypothesis on `p_* O(A)`, fibre-wise `m`-jet stability (needs geometric `lem:6725`), flatness and finiteness of relative Wronskian divisor over `T`, Riemann–Roch `h^0 = ell` on genus-one fibres (given as `m + 1 = ell` parameter), fibrewise degree of flat divisor.

#### `exa:6471` (Del Pezzo surfaces, lines 6471–6536; `core_end_line` 6535; `label: null`) — `in_progress`
- Proved: `r_{2,m} = binom(m+2,2)` (`delPezzo_r_two`, `r_two_eq`); solutions of `e+1 = r_{2,m}` as `(2,1), (5,2), (9,3)` **with explicit hypotheses `1 <= e` (iff), `e <= 9`, `1 <= m`** (`delPezzo_rank_eq_cases` needs `e <= 9`, `1 <= m`; `delPezzo_rank_eq_iff` has `1 <= e`, `e <= 9`, `1 <= m`; `delPezzo_rank_eq_pair_cases`).
- **Why `e <= 9` was added explicitly:** with only `1 <= e, 1 <= m`, `(e,m) = (14,4)` satisfies `14+1 = 15 = binom(6,2) = r(2,4)` and is a counterexample to the three-solution claim. The paper implicitly uses the standard del Pezzo degree bound `K_S^2 <= 9` (with `e = K_S^2`). We never assumed `e <= 9` silently or as an axiom; it is a theorem parameter, and deriving `e <= 9` from geometry is unproved.
- Proved numeric and linear coefficient facts: `r(2,1)=3, c(2,1)=1`, `r(2,2)=6, c(2,2)=4` (`h^0=6=r_{2,2}` at `e=5`), `r(2,3)=10=c(2,3)`, `q(2,3)=0`, `q(2,1)=2`, `q(2,2)=2`, and classes `3*(-v)+1*v = 2*(-v)` (`|-2K|` line 6496), `6*(-v)+4*v = 2*(-v)` (lines 6504, 6523), `10*(-v)+10*v = 0` and `q_{2,3}*(-v) = 0` (lines 6528–6530).
- Not proved (geometric): Riemann–Roch `h^0(S,-K_S) = e+1`, double cover `S -> P^2` branched over quartic and `R_1` = ramification divisor, degree-5 blow-up at 4 points and absence of triple anticanonical singularity at general point (`S, -K_S` 2-jet stable), exceptional `(-1)`-curve support, sum of ten `(-1)`-curves `~ -2K_S`, `R_2` equal to reduced union of the ten curves, and `R_3(P^2, -K) = 0` as a divisor.

#### `prop:4446` (`prop-projective-space-jets`, lines 4446–4467; `core_end_line` 4466) — `in_progress`
- Proved numerical vanishing criterion (`q_{d,m}` part as instructed): `q_eq_zero_iff` (`q d m = 0 <-> m = d+1`), `q_pos_iff` (`0 < q d m <-> m <= d`), `c_lt_r_iff`, `r_eq_c_self_succ` (`r_{d,d+1} = c_{d,d+1}`), `q_eq_zero_self_succ` (`q_{d,d+1} = 0`), `q_pos_of_one_le_le`, `c_lt_r_of_one_le_le`, and bundled `projSpace_jet_vanishing_coeff`, `projSpace_jet_q_vanishing_iff`.
- Not proved: surjectivity of `j_{aH}^m` for `a >= m`, jet stability iff `a = m`, and `j_{mH}^m` being an isomorphism on `P^d` giving `R_m(P^d, mH) = 0`.

#### `prop:3336` (`prop-klt-relative-jet-divisors`, lines 3336–3401; `core_end_line` 3400) and linear definitions — `in_progress`
- Proved abstract additive-group linear coefficient models `Rlin` (`r • A + c • K`), `Dlin` (`R_m + c • B` line 3358), `Dlin_sub_eq` and `D_sub_eq_zsmul` (`D_m - c_{d,m}(K+B) = r_{d,m} A` line 3379), and `anticanonical_zsmul`.
- Not proved: relative Mumford divisor existence/canonicity, sheaf isomorphism `O(R_m) ~= O(r A + c K) ⊗ det^{-1}`, effective Cartier positive multiples, base change, `MCl` class-group equivalence. Also `display_block:3453` (`D_m` definition display in proof) only has abstract group model, so `in_progress`.

#### Plane-cubic vanishing sequence `(0,1,n)` (scope item from `docs/NEXT.md` for Worker JetNumerics)
- `planeCubicSeq n` (`![0, 1, n] : Fin 3 -> N`), entries `planeCubicSeq_zero/one/two`.
- `planeCubicSeq_strictMono`: for `2 <= n`, `(0,1,n)` is strictly increasing on `Fin 3` (`0 < 1 < n`), matching `a_0 < a_1 < a_2` hypothesis of `lem-wronskian`.
- `planeCubic_multiplicityFin`: `mult` sum `sum_{i=0}^2 (a_i - i)` for `(0,1,n)` equals `n - 2` (in `N`). Special values: `planeCubic_multiplicity_nonflex` at `n = 2` gives sequence `(0,1,2)` and multiplicity `0` (non-flex point of a smooth plane cubic has zero Wronskian multiplicity); `planeCubic_multiplicity_flex` at `n = 3` gives sequence `(0,1,3)` and multiplicity `1` (flex point has simple Wronskian zero).
- Relation to `ell^2 = 9`: plane cubic has `d = 2`, genus `g = 1`, `A = O_C(1)` of degree `ell = 3` giving `h^0 = 3 = m + 1` (`m = 2`); `deg R_2 = ell^2 = 9` is proved numerically by our genus-one degree theorems. We do **not** prove geometrically that a smooth plane cubic has exactly 9 flexes or that the sum of local multiplicities equals `deg R_2` — those geometric facts remain unformalised.

## 5. Complete declaration list (all `def` and `theorem` full names, grouped by file)

Module names follow file names; declarations are all inside namespace `Papers.arxiv_2612_25799.JetNumerics`.

### `Papers/arxiv_2612_25799/JetNumerics.lean` (module `Papers.arxiv_2612_25799.JetNumerics`, 47 declarations)

| Kind | Full name | One-sentence description |
|---|---|---|
| `def` | `Papers.arxiv_2612_25799.JetNumerics.r` | Defines the jet rank coefficient `r_{d,m} = binom(d+m, d)`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.c` | Defines the jet correction coefficient `c_{d,m} = binom(d+m, d+1)`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.q` | Defines the anticanonical coefficient `q_{d,m} = r_{d,m} - c_{d,m}` as an integer. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_pos` | Proves `0 < r d m` for all natural `d, m`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_eq_choose_right` | Symmetry form `r d m = (d+m).choose m`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_eq_choose_pred` | For `1 <= m`, `c d m = (d+m).choose (m-1)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_add_c_eq_c_succ` | Pascal recursion `r d m + c d m = c d (m+1)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.pascal_choose` | Raw binomial Pascal identity `choose(d+m,d) + choose(d+m,d+1) = choose(d+m+1,d+1)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_succ_eq_choose_right` | Symmetric form `c d (m+1) = (d+m+1).choose m`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.mul_r_eq` | Proves `m * r d m = (d+1) * c d m` in natural numbers for all `d, m` (line 4904). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_d_zero` | Base case `r d 0 = 1` (line 2637). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_d_zero` | Base case `c d 0 = 0` (line 2637). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_d_zero` | Base value `q d 0 = 1`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.sum_range_choose_eq_choose` | Hockey-stick sum `sum_{i<m} choose(d+i, d) = choose(d+m, d+1)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.sum_range_choose_eq_c` | Hockey-stick sum stated as `sum_{i<m} choose(d+i, d) = c d m` (line 4734). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.sum_Icc_one_sub_choose_eq_c` | One-based hockey-stick sum `sum_{i=1}^m choose(d+(i-1), d) = c_{d,m}`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.sum_Icc_one_paper_form` | Literal paper line 4734 sum `sum_{i=1}^m choose(d+i-1, d) = c_{d,m}` over `Finset.Icc 1 m`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_one` | Curve specialisation `r 1 m = m + 1`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_two_eq` | Surface specialisation `r 2 m = (m+2).choose 2` (line 6483). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_one_eq_choose_two` | Curve coefficient form `c 1 m = (m+1).choose 2`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.two_mul_c_one` | Division-free quadratic formula `2 * c 1 m = m * (m+1)` (line 6853). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_one_eq_div` | Natural division formula `c 1 m = m * (m+1) / 2`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_one_one` | Small value `r 1 1 = 2`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_one_one` | Small value `c 1 1 = 1`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_one_two` | Small value `r 1 2 = 3` (degree-3 rank on curves at order 2). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_one_two` | Small value `c 1 2 = 3`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_cast_rat` | Cast lemma `(q d m : Q) = (r d m : Q) - (c d m : Q)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.mul_q_eq` | Integer identity `(d+1) * q d m = (d+1-m) * r d m` without division. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_eq_formula_rat` | Closed form `r - c = ((d+1-m)/(d+1)) * binom(d+m,d)` in `Q` (line 6441). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_cast_eq_formula_rat` | Closed form `(q d m : Q) = ((d+1-m)/(d+1)) * (r d m : Q)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_display_bundle_rat` | Bundles both equalities of the `q_{d,m}` display (lines 6437-6441) over `Q`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_eq_c_self_succ` | Special symmetry `r d (d+1) = c d (d+1)` (lines 6444, 6450). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_eq_zero_self_succ` | Vanishing `q d (d+1) = 0` (line 6444). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_eq_zero_iff` | Exact vanishing criterion `q d m = 0 <-> m = d + 1`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_pos_iff` | Exact positivity criterion `0 < q d m <-> m <= d`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_lt_r_iff` | Exact strict inequality `c d m < r d m <-> m <= d`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_pos_of_le` | Corollary: `m <= d` implies `0 < q d m`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_lt_r_of_le` | Corollary: `m <= d` implies `c d m < r d m`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_pos_of_one_le_le` | Requested form: `1 <= m` and `m <= d` imply `0 < q d m` (line 6444). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_lt_r_of_one_le_le` | Requested form: `1 <= m` and `m <= d` imply `c d m < r d m`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.Rlin` | Coefficient linear combination `R_m = r_{d,m} * A + c_{d,m} * K` via `nsmul` in an `AddCommGroup`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.Dlin` | Coefficient linear combination `D_m = R_m + c_{d,m} * B` via `nsmul` (line 3358). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.Dlin_sub_eq` | Natural-scalar linear identity `D_m - c_{d,m}(K+B) = r_{d,m} A` (line 3379). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.D_sub_eq_zsmul` | Integer-scalar linear identity `D - c_{d,m}(K+B) = r_{d,m} A` given `R = r A + c K`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.anticanonical_zsmul` | Anticanonical linear combination `r*(-v) + c*v = q_{d,m}*(-v)` over `Z`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.Rlin_one_two` | Curve `m = 2` coefficient combination `Rlin 1 2 A K = 3 * A + 3 * K`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.coeff_pair_one_two` | Coefficient pair `(r 1 2, c 1 2) = (3, 3)`. |

### `Papers/arxiv_2612_25799/JetNumericsWronskian.lean` (module `Papers.arxiv_2612_25799.JetNumericsWronskian`, 46 declarations)

| Kind | Full name | One-sentence description |
|---|---|---|
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.le_of_strictMono_nat` | Strictly increasing `a : N -> N` satisfies `i <= a i` (`StrictMono.le_apply`). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.fin_val_le_of_strictMono` | Strictly increasing `a : Fin (m+1) -> N` satisfies `(i : N) <= a i`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicity` | Defines Wronskian multiplicity `sum_{i=0}^m (a i - i)` over `range (m+1)` in `N`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicity_eq_sub` | Natural `tsub` sum identity `sum (a i - i) = sum a_i - sum i` using `i <= a i`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.sum_wronskianMultiplicity_int` | Untruncated integer sum identity `sum (a i - i) = sum a_i - sum i` over `range (m+1)`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicityFin` | Defines Wronskian multiplicity for sequences indexed by `Fin (m+1)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicityFin_eq_sub` | Natural `tsub` sum formula for `Fin (m+1)`-indexed strictly monotone sequences. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.sum_fin_wronskianMultiplicity_int` | Integer sum difference formula for `Fin (m+1)`-indexed sequences. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_int` | Integer identity `(m+1)(l + m(g-1)) = r_{1,m} l + c_{1,m}(2g-2)` (lines 6735-6736). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_rat` | Rational version of `(m+1)(l + m(g-1)) = r_{1,m} l + c_{1,m}(2g-2)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.deg_Rlin_rat` | For `deg : V ->+ Q`, `deg (Rlin d m A K) = r_{d,m} deg A + c_{d,m} deg K`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.deg_Rlin_curve_formula` | Curve degree formula `deg (Rlin 1 m A K) = (m+1)(l + m(g-1))` from `deg A = l`, `deg K = 2g-2`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.genus_one_m_eq_pred` | Genus-one parameter relation: `m + 1 = l` implies `m = l - 1` in `N` (line 6896). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.genus_one_m_eq_pred_int` | Integer version `(m : Z) = l - 1` from `(m : Z) + 1 = l`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_genus_one_int` | Genus-one degree `(m+1)(l + m(1-1)) = l^2` over `Z` from `m+1 = l`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_genus_one_rat` | Genus-one degree `(m+1)(l + m(1-1)) = l^2` over `Q` from `m+1 = l`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.wronskian_rc_degree_genus_one_int` | Genus-one `r_{1,m} l + c_{1,m}(2*1-2) = l^2` over `Z`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.genus_one_ell_three_m` | From `m + 1 = 3` deduces `m = 2`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.wronskian_genus_one_ell_three_int` | Explicit `ell = 3` case: `r_{1,2}*3 + c_{1,2}*(2*1-2) = 3^2` in `Z` (equals 9). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.wronskian_genus_one_ell_three_rat` | Explicit `ell = 3` case in `Q`: Wronskian degree expression equals `3^2 = 9`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.descFact` | Defines descending factorial polynomial value `descFact x i = prod_{k<i} (x - k)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.descPochhammer_eval_eq_descFact` | Connects `descFact` with Mathlib `descPochhammer K i` evaluation. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.descMat` | Defines unscaled falling-factorial matrix `(descFact (v j) i)_{i,j}`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.binomMat` | Defines binomial Wronskian matrix `(binom(a j, i))_{i,j}` over a field. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_descMat` | Proves `det (descMat v) = det (Matrix.vandermonde v)` via monic polynomial matrix theorem. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_descMat_ne_zero_of_injective` | Nonzero determinant of `descMat v` whenever `v` is injective. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.injective_cast_strictMono` | Strictly increasing natural `a` maps to injective `v j = (a j : K)` in a CharZero field. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_descMat_ne_zero_of_strictMono` | CharZero nonvanishing of `det (descMat ((a j : K)))` for strictly increasing `a`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.binomMat_eq_rowScale_descMat` | Entrywise row scaling `binom(a_j, i) = (i!)^{-1} * descFact (a_j) i`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_binomMat_eq_prod_inv_fact_mul_vandermonde` | Determinant factorisation `det binomMat = (prod (i!)^{-1}) * det Vandermonde`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_binomMat_eq_vandermonde_prod` | Explicit product form over pairs `i < j` (`j in Finset.Ioi i`) matching lines 6817-6820. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_binomMat_eq_prod_div_vandermonde` | Exact quotient Vandermonde formula `det binomMat = (prod_{i<j}(a_j-a_i)) / (prod i!)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.prod_inv_factorial_ne_zero` | The row-scaling product `prod_{i<n} ((i! : K)^{-1})` is nonzero in a CharZero field. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_binomMat_ne_zero_of_strictMono` | CharZero nonvanishing of `det (binomMat a)` for strictly increasing `a` (lines 6833-6834). |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.scaleRows` | Defines row scaling matrix product `Matrix.diagonal d * M`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.scaleRows_apply` | Entrywise formula `scaleRows d M i j = d i * M i j`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_scaleRows` | Determinant scaling formula `det (scaleRows d M) = (prod d) * det M`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_scaleRows_ne_zero_iff` | Row scaling by nonzero factors preserves `det != 0` (iff). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_invFact_scaleRows_ne_zero_iff` | Factorial row scaling by `(i!)^{-1}` preserves determinant nonvanishing (iff). |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.wronskianMat` | Defines classical Wronskian matrix `((derivative^[i]) (f j)).eval z`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.jetMat` | Defines normalised jet evaluation matrix with row factors `(i!)^{-1}`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.jetMat_entry` | Entrywise formula for `jetMat f z i j` as `(i!)^{-1}` times iterated derivative at `z`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.factorial_mul_taylor_coeff` | Proves `i! * (f.taylor z).coeff i = ((derivative^[i]) f).eval z` (line 6794). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.taylor_coeff_eq_inv_factorial_mul_deriv` | Proves `(f.taylor z).coeff i = (i!)^{-1} * (d^i f)(z)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.jetMat_entry_eq_taylor_coeff` | Identifies each `jetMat` entry with the Taylor coefficient `(f_j.taylor z).coeff i`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_jetMat_ne_zero_iff_det_wronskianMat` | Jet evaluation determinant nonzero iff classical Wronskian determinant nonzero (lines 6837-6843). |

### `Papers/arxiv_2612_25799/JetNumericsExamples.lean` (module `Papers.arxiv_2612_25799.JetNumericsExamples`, 33 declarations)

| Kind | Full name | One-sentence description |
|---|---|---|
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.delPezzo_r_two` | Del Pezzo rank formula `r 2 m = (m+2).choose 2` (line 6483). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_two_one` | Numeric value `r 2 1 = 3`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_two_one` | Numeric value `c 2 1 = 1`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_two_two` | Numeric value `r 2 2 = 6` (line 6504). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_two_two` | Numeric value `c 2 2 = 4`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.r_two_three` | Numeric value `r 2 3 = 10`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.c_two_three` | Numeric value `c 2 3 = 10`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_two_three` | Numeric vanishing coefficient `q 2 3 = 0` (lines 6528-6530). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_two_one` | Numeric value `q 2 1 = 2`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.q_two_two` | Numeric value `q 2 2 = 2`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.delPezzo_rank_eq_cases` | Given `e <= 9`, `1 <= m`, and `e+1 = r 2 m`, proves `(e,m)` is one of the three listed pairs. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.delPezzo_rank_eq_iff` | Exact iff for `e + 1 = r 2 m` under `1 <= e <= 9` and `1 <= m` (lines 6485-6488). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.delPezzo_rank_eq_pair_cases` | Ordered-pair form of the three Del Pezzo solutions `(e, m)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg2_R1_nsmul` | Coefficient identity `3*(-v) + 1*v = 2*(-v)` for degree-2 Del Pezzo `R_1` (line 6496). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg2_R1_Rlin` | `Rlin 2 1 (-v) v = 2 * (-v)` from general `r` and `c` definitions. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg2_R1_zsmul` | Integer-scalar form `r_{2,1}*(-v) + c_{2,1}*v = 2*(-v)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg5_R2_nsmul` | Coefficient identity `6*(-v) + 4*v = 2*(-v)` for degree-5 Del Pezzo `R_2` (lines 6504, 6523). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg5_R2_Rlin` | `Rlin 2 2 (-v) v = 2 * (-v)` from general `r` and `c` definitions. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg9_R3_Rlin_zero` | Degree-9 case coefficient vanishing `Rlin 2 3 (-v) v = 0` (line 6530 coefficient shadow). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg9_anticanonical_zsmul_zero` | Integer-scalar anticanonical combination vanishes at `m = 3` via `q_{2,3} = 0`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.projSpace_jet_vanishing_coeff` | Bundled `r_{d,d+1} = c_{d,d+1}` and `q_{d,d+1} = 0` vanishing criterion (prop:4446 numerical part). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.projSpace_jet_q_vanishing_iff` | Exact `q_{d,m}` vanishing criterion `m = d + 1`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.genus_one_degree_sq_nat` | Natural-number genus-one degree `l^2` from `m + 1 = l` and `1 <= l`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.curve_R2_coeff_and_degree` | Curve `R_2` combination `3*A + 3*K` and degree `3*l + 3*(2g-2)` under `deg` hom. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.genus_one_ell_three_R2_degree` | End-to-end check: at `l = 3, g = 1`, `R_2 = 3A + 3K` and `deg R_2 = 3^2 = 9`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.planeCubicSeq` | Defines plane-cubic vanishing sequence `(0, 1, n)` as a `Fin 3 -> N` function. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubicSeq_zero` | First entry of plane-cubic sequence `(0,1,n)` is `0`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubicSeq_one` | Second entry of plane-cubic sequence `(0,1,n)` is `1`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubicSeq_two` | Third entry of plane-cubic sequence `(0,1,n)` is `n`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubicSeq_strictMono` | Proves `(0,1,n)` is strictly monotone on `Fin 3` when `2 <= n`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubic_multiplicityFin` | Computes Wronskian multiplicity of `(0,1,n)` as `n - 2` in `N`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubic_multiplicity_nonflex` | Computes multiplicity `0` for the non-flex parameter `n = 2`, sequence `(0,1,2)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubic_multiplicity_flex` | Computes multiplicity `1` for the flex parameter `n = 3`, sequence `(0,1,3)`. |

## 6. Ready-to-use `lean_declarations` suggestions for paper-owner (schema 2.0.0 `units`)

All unit IDs below were programmatically verified to exist in committed `paper-map.json` (schema 2.0.0, latest main). Paper-owner/reviewer must fill the companion fields: for `formalized`, set `cloud_run_url` (and `worker`); for `proved` on equations, set `cloud_run_url`, `axiom_footprint`, `worker`, plus independent non-writer `reviewer` and `review_note` written by that reviewer (`reviewer != worker`). All `theorem_env` lists are partial and must use `status: "in_progress"` (never `proved`).

- `display_block:363` -> `status: "formalized"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.r",
    "Papers.arxiv_2612_25799.JetNumerics.c"
  ]
  ```
- `display_block:2632` -> `status: "formalized"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.r",
    "Papers.arxiv_2612_25799.JetNumerics.c"
  ]
  ```
- `display_block:4733` -> `status: "proved (equation; full statement proved)"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.sum_Icc_one_paper_form",
    "Papers.arxiv_2612_25799.JetNumerics.sum_range_choose_eq_c"
  ]
  ```
- `display_block:6436` -> `status: "proved (equation; full statement over Q proved)"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.q_display_bundle_rat",
    "Papers.arxiv_2612_25799.JetNumerics.q_cast_rat",
    "Papers.arxiv_2612_25799.JetNumerics.q_eq_formula_rat",
    "Papers.arxiv_2612_25799.JetNumerics.q"
  ]
  ```
- `display_block:6816` -> `status: "proved (equation; full determinant identity proved)"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.det_binomMat_eq_prod_div_vandermonde",
    "Papers.arxiv_2612_25799.JetNumerics.det_binomMat_eq_vandermonde_prod",
    "Papers.arxiv_2612_25799.JetNumerics.binomMat"
  ]
  ```
- `prose_block:4903` -> `status: "in_progress"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.mul_r_eq"
  ]
  ```
- `prose_block:2637` -> `status: "in_progress (pure boundary values r_{d,0}=1, c_{d,0}=0 proved)"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.r_d_zero",
    "Papers.arxiv_2612_25799.JetNumerics.c_d_zero"
  ]
  ```
- `prop:3336` -> `status: "in_progress"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.Rlin",
    "Papers.arxiv_2612_25799.JetNumerics.Dlin",
    "Papers.arxiv_2612_25799.JetNumerics.Dlin_sub_eq",
    "Papers.arxiv_2612_25799.JetNumerics.D_sub_eq_zsmul"
  ]
  ```
- `display_block:3453` -> `status: "in_progress"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.Dlin",
    "Papers.arxiv_2612_25799.JetNumerics.Dlin_sub_eq",
    "Papers.arxiv_2612_25799.JetNumerics.D_sub_eq_zsmul"
  ]
  ```
- `prop:4446` -> `status: "in_progress"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.r_eq_c_self_succ",
    "Papers.arxiv_2612_25799.JetNumerics.q_eq_zero_self_succ",
    "Papers.arxiv_2612_25799.JetNumerics.q_eq_zero_iff",
    "Papers.arxiv_2612_25799.JetNumerics.q_pos_iff",
    "Papers.arxiv_2612_25799.JetNumerics.c_lt_r_iff",
    "Papers.arxiv_2612_25799.JetNumerics.projSpace_jet_vanishing_coeff",
    "Papers.arxiv_2612_25799.JetNumerics.projSpace_jet_q_vanishing_iff",
    "Papers.arxiv_2612_25799.JetNumerics.q_pos_of_one_le_le",
    "Papers.arxiv_2612_25799.JetNumerics.c_lt_r_of_one_le_le"
  ]
  ```
- `exa:6471` -> `status: "in_progress"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.r_two_eq",
    "Papers.arxiv_2612_25799.JetNumerics.delPezzo_r_two",
    "Papers.arxiv_2612_25799.JetNumerics.r_two_one",
    "Papers.arxiv_2612_25799.JetNumerics.c_two_one",
    "Papers.arxiv_2612_25799.JetNumerics.r_two_two",
    "Papers.arxiv_2612_25799.JetNumerics.c_two_two",
    "Papers.arxiv_2612_25799.JetNumerics.r_two_three",
    "Papers.arxiv_2612_25799.JetNumerics.c_two_three",
    "Papers.arxiv_2612_25799.JetNumerics.q_two_three",
    "Papers.arxiv_2612_25799.JetNumerics.q_two_one",
    "Papers.arxiv_2612_25799.JetNumerics.q_two_two",
    "Papers.arxiv_2612_25799.JetNumerics.delPezzo_rank_eq_cases",
    "Papers.arxiv_2612_25799.JetNumerics.delPezzo_rank_eq_iff",
    "Papers.arxiv_2612_25799.JetNumerics.delPezzo_rank_eq_pair_cases",
    "Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg2_R1_nsmul",
    "Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg2_R1_Rlin",
    "Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg2_R1_zsmul",
    "Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg5_R2_nsmul",
    "Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg5_R2_Rlin",
    "Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg9_R3_Rlin_zero",
    "Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg9_anticanonical_zsmul_zero"
  ]
  ```
- `lem:6725` -> `status: "in_progress"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.le_of_strictMono_nat",
    "Papers.arxiv_2612_25799.JetNumerics.fin_val_le_of_strictMono",
    "Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicity",
    "Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicity_eq_sub",
    "Papers.arxiv_2612_25799.JetNumerics.sum_wronskianMultiplicity_int",
    "Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicityFin",
    "Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicityFin_eq_sub",
    "Papers.arxiv_2612_25799.JetNumerics.sum_fin_wronskianMultiplicity_int",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_int",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_rat",
    "Papers.arxiv_2612_25799.JetNumerics.deg_Rlin_rat",
    "Papers.arxiv_2612_25799.JetNumerics.deg_Rlin_curve_formula",
    "Papers.arxiv_2612_25799.JetNumerics.genus_one_m_eq_pred",
    "Papers.arxiv_2612_25799.JetNumerics.genus_one_m_eq_pred_int",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_genus_one_int",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_genus_one_rat",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_rc_degree_genus_one_int",
    "Papers.arxiv_2612_25799.JetNumerics.genus_one_ell_three_m",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_genus_one_ell_three_int",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_genus_one_ell_three_rat",
    "Papers.arxiv_2612_25799.JetNumerics.descFact",
    "Papers.arxiv_2612_25799.JetNumerics.descPochhammer_eval_eq_descFact",
    "Papers.arxiv_2612_25799.JetNumerics.descMat",
    "Papers.arxiv_2612_25799.JetNumerics.binomMat",
    "Papers.arxiv_2612_25799.JetNumerics.det_descMat",
    "Papers.arxiv_2612_25799.JetNumerics.det_descMat_ne_zero_of_injective",
    "Papers.arxiv_2612_25799.JetNumerics.injective_cast_strictMono",
    "Papers.arxiv_2612_25799.JetNumerics.det_descMat_ne_zero_of_strictMono",
    "Papers.arxiv_2612_25799.JetNumerics.binomMat_eq_rowScale_descMat",
    "Papers.arxiv_2612_25799.JetNumerics.det_binomMat_eq_prod_inv_fact_mul_vandermonde",
    "Papers.arxiv_2612_25799.JetNumerics.det_binomMat_eq_vandermonde_prod",
    "Papers.arxiv_2612_25799.JetNumerics.det_binomMat_eq_prod_div_vandermonde",
    "Papers.arxiv_2612_25799.JetNumerics.prod_inv_factorial_ne_zero",
    "Papers.arxiv_2612_25799.JetNumerics.det_binomMat_ne_zero_of_strictMono",
    "Papers.arxiv_2612_25799.JetNumerics.scaleRows",
    "Papers.arxiv_2612_25799.JetNumerics.scaleRows_apply",
    "Papers.arxiv_2612_25799.JetNumerics.det_scaleRows",
    "Papers.arxiv_2612_25799.JetNumerics.det_scaleRows_ne_zero_iff",
    "Papers.arxiv_2612_25799.JetNumerics.det_invFact_scaleRows_ne_zero_iff",
    "Papers.arxiv_2612_25799.JetNumerics.wronskianMat",
    "Papers.arxiv_2612_25799.JetNumerics.jetMat",
    "Papers.arxiv_2612_25799.JetNumerics.jetMat_entry",
    "Papers.arxiv_2612_25799.JetNumerics.factorial_mul_taylor_coeff",
    "Papers.arxiv_2612_25799.JetNumerics.taylor_coeff_eq_inv_factorial_mul_deriv",
    "Papers.arxiv_2612_25799.JetNumerics.jetMat_entry_eq_taylor_coeff",
    "Papers.arxiv_2612_25799.JetNumerics.det_jetMat_ne_zero_iff_det_wronskianMat",
    "Papers.arxiv_2612_25799.JetNumerics.r_one",
    "Papers.arxiv_2612_25799.JetNumerics.two_mul_c_one",
    "Papers.arxiv_2612_25799.JetNumerics.c_one_eq_div",
    "Papers.arxiv_2612_25799.JetNumerics.Rlin",
    "Papers.arxiv_2612_25799.JetNumerics.Dlin"
  ]
  ```
- `cor:6858` -> `status: "in_progress"`:
  ```json
  [
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_int",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_rat",
    "Papers.arxiv_2612_25799.JetNumerics.deg_Rlin_curve_formula",
    "Papers.arxiv_2612_25799.JetNumerics.genus_one_m_eq_pred",
    "Papers.arxiv_2612_25799.JetNumerics.genus_one_m_eq_pred_int",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_genus_one_int",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_genus_one_rat",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_rc_degree_genus_one_int",
    "Papers.arxiv_2612_25799.JetNumerics.genus_one_ell_three_m",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_genus_one_ell_three_int",
    "Papers.arxiv_2612_25799.JetNumerics.wronskian_genus_one_ell_three_rat",
    "Papers.arxiv_2612_25799.JetNumerics.r_one_two",
    "Papers.arxiv_2612_25799.JetNumerics.c_one_two",
    "Papers.arxiv_2612_25799.JetNumerics.coeff_pair_one_two",
    "Papers.arxiv_2612_25799.JetNumerics.Rlin_one_two",
    "Papers.arxiv_2612_25799.JetNumerics.curve_R2_coeff_and_degree",
    "Papers.arxiv_2612_25799.JetNumerics.genus_one_ell_three_R2_degree",
    "Papers.arxiv_2612_25799.JetNumerics.genus_one_degree_sq_nat"
  ]
  ```
