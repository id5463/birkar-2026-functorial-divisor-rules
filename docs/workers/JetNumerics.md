# Worker JetNumerics report (wave 1 integrated on `main`; wave 2 supplementary PR open)

Author: **Worker JetNumerics** (independent Lean 4 chapter proof worker under `paper-owner`).

## 1. PRs, branches, cloud CI runs, and manifest safety

- Branch: `worker/jet-numerics` (repo `id5463/birkar-2026-functorial-divisor-rules`).
- Wave 1 PR #4: https://github.com/id5463/birkar-2026-functorial-divisor-rules/pull/4 — **already merged/integrated into `main`** by `paper-owner` (strict integration commit `f3a9009`, integration merge `bb52af6`; final wave-1 head `ae1cd990e19c9ca3bdc14b0400034abd76cdace1` had green CI https://github.com/id5463/birkar-2026-functorial-divisor-rules/actions/runs/51035335239). Wave-1 `paper-map.json` statuses and `lean_declarations` were already synced by `paper-owner` on `main`.
- Wave 2 supplementary PR (this batch): https://github.com/id5463/birkar-2026-functorial-divisor-rules/pull/11 (PR `#11`).
- Wave 2 code-verified head SHA at time of writing this report: `575937282c4e007bbf4787a0f8bea69e7a025dea`.
- Wave 2 green cloud CI run URL (`Lean Paper CI`, `conclusion = success` on that code head): https://github.com/id5463/birkar-2026-functorial-divisor-rules/actions/runs/51042553897
- After adding this report (`docs/workers/JetNumerics.md` only; markdown files are not hashed in `proof-manifest.json`), the final branch head is verified by its own `Lean Paper CI` run linked on the wave-2 PR checks (reported to `paper-owner` in the final message).

### 1.1 Manifest hash integrity (critical detail after wave-1 merge)

- Wave-1 modules `JetNumerics.lean`, `JetNumericsWronskian.lean`, `JetNumericsExamples.lean` are now **listed in `proof-manifest.json`** on `main`. To avoid any `verify_repo.py` source-hash mismatch, wave 2 leaves all three **byte-for-byte identical to `proof-manifest.json` hashes** (verified locally with Python SHA-256 over all `proof-manifest.json` entries).
- All wave-2 new Lean declarations (30 total) live in **one brand-new flat module** `Papers/arxiv_2612_25799/JetNumericsTwisting.lean` (module name `Papers.arxiv_2612_25799.JetNumericsTwisting`, declarations inside namespace `Papers.arxiv_2612_25799.JetNumerics`). No subdirectories were created.
- The ONLY extra module outside `proof-manifest.json` right now is `Papers/arxiv_2612_25799/JetNumericsTwisting.lean`, so CI on `worker/*` PR prints:
```json
WORKER_EXTRA_MODULES_JSON {"Papers/arxiv_2612_25799/JetNumericsTwisting.lean": "3cb0403a2085b8b8ae7a2122baf130c0930cc663c2e9acbf1c3dd7ac10b18179"}
```
- `proof-manifest.json`, `paper-map.json`, `Basic.lean`, `Audit.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `inventory-summary.json`, `formalization.yaml`, `README.md`, `docs/SourceMap.md`, `docs/NEXT.md`, `scripts/*`, `.github/*` are NOT modified by our wave-2 commits (they match `origin/main` merged in).

### 1.2 Redline and axiom compliance

- Zero `sorry`, zero `admit`, zero custom `axiom`, zero `megatheorem`, zero `native_decide` (`Lean.ofReduceBool`). Only `propext`, `Classical.choice`, `Quot.sound` used; verified by strict `axiom-audit` in cloud CI.
- Zero local `lake`/`lean` invocations; zero `pwsh` calls; zero `web_search` calls. Every new formula (matrix `det(u•A)=u^n det A`, twist cancellation, `Module ℚ` factorization with nonzero denominator, `n ∈ {2,3}` multiplicities, `t<1` klt bounds) was checked numerically in Python before Lean formalization.
- No `.tex`/`.pdf`/`.source/` files committed. Birkar's own results (`prop:2968`, `lem:6725`, `cor:6858`) are never marked as external megatheorems and are never overclaimed as `proved` from partial algebra.

## 2. Wave-2 coverage details for the three Birkar environments and twisting segment

### 2.1 `prop:2968` (`prop-relative-jet-divisors`, TeX lines 2968–3031; schema-2 `end_line` = `core_end_line` = 3031)
- Suggested status: **`in_progress`** (currently `unmapped` on `main`; `theorem_env`, so `in_progress` is valid and never `proved`). Suggested `worker` = `"JetNumerics"`.
- Personally verified TeX via `read`: hypothesis `p : X → S` smooth separated relative dimension `d`, geometrically integral fibres, `L` invertible, `m ≥ 0` (line 2970); `p_*L` locally free rank `r_{d,m}` commuting with arbitrary base change (line 2972); fibrewise jet map generic isomorphism (lines 2973–2981). `M_m := det P^m_{X/S}(L) ⊗ (det p^* p_* L)^{-1}` at lines 2983–2989; `s_m := det j` at lines 2990–2994; `R_m := Z(s_m)` at lines 2995–2998. Item (3) line bundle isomorphism `eq-relative-jet-divisor-line-bundle` at lines 3018–3026:
  `O_X(R_m(X/S,L)) ≅ L^{⊗ r_{d,m}} ⊗ ω_{X/S}^{⊗ c_{d,m}} ⊗ (det p^* p_* L)^{-1}` — **the factor `(det p^* p_* L)` on line 3024–3025 indeed carries negative exponent `^{-1}`**. `ω_{X/S} := det Ω^1_{X/S}` at line 3027.
- What we proved (pure additive commutative group model of Pic/divisor classes, where tensor `⊗` is `+`, `L^{⊗ r}` is `r • L`, and inverse `M^{-1}` is additive `- M` / `+ (-M)`):
  - `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle` — Defines additive Pic class model `r_{d,m} • L + c_{d,m} • K - M` with `- M` for the negative exponent `(det p^* p_* L)^{-1}` (lines 2988, 3025).
  - `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle_eq_add_neg` — Shows `- M` equals additive inverse `+ (-M)` for the inverse line bundle factor.
  - `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle_eq_Rlin_sub` — Connects `RclassLineBundle` to `Rlin` minus the `det` line bundle class `M`.
  - `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle_one_two` — Curve `d=1, m=2` instance: `RclassLineBundle 1 2 L K M = 3 • L + 3 • K - M`.
  - `Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass` — Defines additive model `Pdet - E` of `M_m = det P^m ⊗ (det p^* p_* L)^{-1}` (lines 2983–2989).
  - `Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass_eq_add_neg` — Writes `MLineBundleClass` as `Pdet + (-E)` representing tensoring with inverse line bundle.
  - `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundleRat` — Rational `Module ℚ` scalar version of the `prop:2968` line-bundle class model.
  - `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundleRat_factor_c` — Factors out `c_{d,m}` over `Module ℚ` with explicit denominator nonzero hypothesis `c_{d,m} ≠ 0`.
  - `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundleRat_factor_r` — Factors out `r_{d,m}` over `Module ℚ` unconditionally using `r_{d,m} > 0`.
  - Explanation of model: `RclassLineBundle d m L K M = r_{d,m} • L + c_{d,m} • K - M` represents `L^{⊗ r_{d,m}} ⊗ ω_{X/S}^{⊗ c_{d,m}} ⊗ (det p^* p_* L)^{-1}` (here `K` models `ω_{X/S}`, `M` models the class of `det p^* p_* L`). `RclassLineBundle_eq_add_neg` proves the negative term is exactly `+ (-M)`; `RclassLineBundle_eq_Rlin_sub` connects to `Rlin` (`r • L + c • K`) minus `M`. `RclassLineBundle_one_two` records the `r_{1,2} = c_{1,2} = 3` instance `3 • L + 3 • K - M`. `MLineBundleClass Pdet E = Pdet - E` models `M_m = det P^m ⊗ (det p^* p_* L)^{-1}`.
  - Division discipline respected: factorizations involving fractions are stated ONLY over `[Module ℚ V]` with explicit nonzero denominator hypothesis (`RclassLineBundleRat_factor_c` assumes `hc : (c d m : ℚ) ≠ 0`), or use `r_{d,m}` whose positivity (`r_pos`) proves `r_{d,m} ≠ 0` internally (`RclassLineBundleRat_factor_r`). No division in an integer additive group was ever performed.
- Missing geometric statement (why `in_progress`): all sheaf/scheme geometry — existence of `M_m`, global section `s_m = det j`, zero scheme `R_m = Z(s_m)`; (1) relative effective Cartier / flatness over `S`; (2) arbitrary base change `R_m(X_T/T, g_X^* L) = g_X^* R_m` and geometric-fibre restriction equality; (3) actual sheaf isomorphism `O_X(R_m) ≅ ...`; (4) invariance under family-with-line-bundle isomorphisms. Not formalised and NOT megatheorem-ed.

### 2.2 `lem:6725` (`lem-wronskian`, TeX lines 6725–6754, `core_end_line` 6753, `eq-wronskian-multiplicity` label at line 6748)
- Current status on `main`: already **`in_progress`** with 51 wave-1 `lean_declarations` (must stay `in_progress` — full geometric curve statement not formalised). Wave 2 recommends **appending** (set union, never deleting existing entries) the 9 new plane-cubic and klt numerical declarations listed below.
- Newly proved plane-cubic / `deg A = 3` (`m = 2`) numerical sub-conclusions:
  - `Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq` — Defines natural-index parameter sequence `a i` for `(0, 1, n)`.
  - `Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_zero` — Value `planeCubicNatSeq n 0 = 0`.
  - `Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_one` — Value `planeCubicNatSeq n 1 = 1`.
  - `Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_two` — Value `planeCubicNatSeq n 2 = n`.
  - `Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_range_sum` — Computes `∑_{i ∈ range 3} (a i - i) = n - 2` for `(0,1,n)`.
  - `Papers.arxiv_2612_25799.JetNumerics.planeCubic_wronskianMultiplicity_nat` — Instance of general `wronskianMultiplicity` at `m = 2` for `(0,1,n)` equal to `n - 2`.
  - `Papers.arxiv_2612_25799.JetNumerics.planeCubic_vanishing_sequence_mem` — Bundles `StrictMono`, `range 3` sum, `m=2` multiplicity, and `n-2 ∈ {0,1}` for `n ∈ {2,3}`.
  - `Papers.arxiv_2612_25799.JetNumerics.klt_mult_t_bound` — Proves `0 ≤ t * mult < 1` for `0 < t < 1` and multiplicity `mult ∈ {0,1}`.
  - `Papers.arxiv_2612_25799.JetNumerics.planeCubic_klt_t_bound` — Specializes small `t < 1` klt numeric bound to `n ∈ {2,3}` and multiplicity `n - 2`.
- Combined with wave-1 `planeCubicSeq` (`![0,1,n]` on `Fin 3`) and `planeCubicSeq_strictMono` / `planeCubic_multiplicity_nonflex` / `planeCubic_multiplicity_flex` (already on `main`):
  - For `n ∈ ({2, 3} : Finset ℕ)` (`n = 2` or `n = 3`), `(0,1,n)` satisfies `StrictMono` (`0 < 1 < n`), `∑_{i ∈ Finset.range 3} (a i - i) = n - 2`, general `wronskianMultiplicity ... 2 = n - 2` (the `m = 2` instance of `wronskianMultiplicity` from line 6751), and `n - 2 ∈ ({0, 1} : Finset ℕ)`.
  - `n = 2` gives sequence `(0,1,2)` and multiplicity `0` (non-flex point); `n = 3` gives `(0,1,3)` and multiplicity `1` (simple flex point).
  - Small parameter `klt` numeric inequality: for `0 < t` and `t < 1` (`t : ℚ`) and multiplicity `mult ∈ {0, 1}`, `0 ≤ t * (mult : ℚ) ∧ t * (mult : ℚ) < 1` (`klt_mult_t_bound`), specialised to `n - 2` for `n ∈ {2,3}` (`planeCubic_klt_t_bound`). These are key numerical sub-conclusions for `lem:6725` and the plane-cubic small-`t` klt mechanism; geometric reducedness/klt of divisors themselves is not formalised here.
- Remaining unformalised geometric parts of `lem:6725` (same boundary as wave 1): adapted basis existence/independence from vanishing filtration, completed local ring and principal parts identifications, `k((z))` Laurent series determinant valuation with higher-order terms, geometric `m`-jet stability on smooth polarised curve and equality of `R_m` with Wronskian divisor / `mult_x` identification. (Note line 6723 cites Deopurkar–Patel Prop. 3.1 as classical background, but `lem:6725` is a Birkar-paper `theorem_env` and is never megatheorem-eligible.)

### 2.3 `cor:6858` (`cor-relative-wronskians`; item id `cor:6858`)
- Line numbers: TeX statement environment spans lines 6858–6883 (`\end{cor}` at line 6883), proof lines 6885–6897. In schema 2.0.0 `paper-map.json` the unit `cor:6858` has `end_line = 6884` and `core_end_line = 6883` (the v1 `end_line = 6883` equals v2 `core_end_line`).
- Current status on `main`: already `in_progress` with 18 wave-1 `lean_declarations`; wave 2 leaves its `lean_declarations` unchanged and keeps it `in_progress`.
- Already proved numerical conclusions (all on `main`): fibre degree `(m+1)(ℓ + m(g-1))` in `ℤ`/`ℚ`/`deg` hom forms, genus-one `m = ℓ - 1` from `m + 1 = ℓ` (`ℓ > 0`) and degree `ℓ²`, explicit `ℓ = 3, m = 2` degree `9 = 3²`, `r_{1,2} = 3`, `c_{1,2} = 3`, `R_2` class model `3•A + 3•K`.
- Missing family geometry: `p : 𝒳 → T` smooth projective relative dimension 1 with geometrically integral fibres, `H = p_* O_𝒳(𝒜)` locally free of rank `m+1` commuting with base change (lines 6862–6868) implying relative `m`-jet stability (line 6868), relative Wronskian divisor finite and flat over `T` (via `prop:2968` in proof lines 6886–6890), Riemann–Roch `h^0(𝒳_t, 𝒜_t) = ℓ` on genus-one fibres (lines 6892–6895).

### 2.4 `rem:3134` (`rem-relative-jets-base-twist`, TeX lines 3134–3165, `core_end_line` 3164) and `R_2` twisting independence
- This remark is also a `theorem_env` unit in schema-2 `paper-map.json` (`id: "rem:3134"`, `env: "rem"`, `label: "rem-relative-jets-base-twist"`, currently `unmapped` on `main`). Suggested status: **`in_progress`** (`worker: "JetNumerics"`). It is a Birkar-paper environment, so never `megatheorem`; full divisor-level statement not proved by our algebra, so only `in_progress`.
- TeX content (`read` verified): `R_m(X/S, L ⊗ p^* N) = R_m(X/S, L)` at lines 3136–3140; projection formula `p_*(L ⊗ p^* N) ≃ p_* L ⊗ N` at lines 3141–3144; relative principal-parts isomorphism `P_{X/S}^m(L ⊗ p^* N) ≅ P_{X/S}^m(L) ⊗ p^* N` at lines 3145–3150; new jet morphism `j_{L/S}^m ⊗ id_{p^* N}` at lines 3151–3154; unchanged determinantal divisor explanation line 3155; hypotheses unchanged and `R_m(X/S, A)` well-defined for `A ∈ Pic(X/S)` independent of representing `L` at lines 3157–3163. Downstream uses of this twist independence occur at lines 3479–3488 and 4145–4149.
- What we proved in pure algebra (`JetNumericsTwisting.lean`):
  - `Papers.arxiv_2612_25799.JetNumerics.det_smul_fin` — Proves `det (u • A) = u^n * det A` for `Fin n` matrices over a commutative ring.
  - `Papers.arxiv_2612_25799.JetNumerics.det_smul_three` — Proves 3×3 determinant scaling `det (u • A) = u^3 * det A` (rank-3 cubic twist factor).
  - `Papers.arxiv_2612_25799.JetNumerics.det_smul_card_three` — General index version of 3×3 determinant scaling when `Fintype.card ι = 3`.
  - `Papers.arxiv_2612_25799.JetNumerics.unit_pow_span_eq` — Proves `Ideal.span {u^k * d} = Ideal.span {d}` for unit `u` and any `k`.
  - `Papers.arxiv_2612_25799.JetNumerics.units_pow_span_eq` — Units-type `u : Rˣ` version of principal ideal invariance under `u^k` scaling.
  - `Papers.arxiv_2612_25799.JetNumerics.det_three_unit_span_eq` — Shows scaling a 3×3 matrix by a unit leaves its determinant principal ideal unchanged.
  - `Papers.arxiv_2612_25799.JetNumerics.det_fin_unit_span_eq` — General `Fin n` determinant principal ideal invariance under unit matrix scaling.
  - `Papers.arxiv_2612_25799.JetNumerics.twist_three_cancel` — Cube twist cancellation `(P + 3 • n) - (E + 3 • n) = P - E` in an additive commutative group.
  - `Papers.arxiv_2612_25799.JetNumerics.twist_k_cancel` — General `k`-fold twist cancellation `(P + k • n) - (E + k • n) = P - E`.
  - `Papers.arxiv_2612_25799.JetNumerics.twist_three_cancel_zsmul` — Integer-scalar `(3 : ℤ) • n` version of triple twist cancellation.
  - `Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass` — Defines additive model `Pdet - E` of `M_m = det P^m ⊗ (det p^* p_* L)^{-1}` (lines 2983–2989).
  - `Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass_eq_add_neg` — Writes `MLineBundleClass` as `Pdet + (-E)` representing tensoring with inverse line bundle.
  - `Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass_twist_three_invariant` — Shows `M_m` determinant difference class invariant under common triple twist `3 • n`.
  - `Papers.arxiv_2612_25799.JetNumerics.R2_class_independent_of_twist` — States `R_2` determinant difference class after triple twist equals `P - E` independent of `n`.
- How the algebra models the mechanism:
  - Matrix determinant scaling `det (u • A) = u^n det A` (`Fin n`, `3 × 3` `Fin 3`, and any `Fintype.card ι = 3` index type) formalises the cubic twist scalar factor `u^3` at rank 3 (`r_{1,2} = 3`).
  - Unit power `u^k` (`IsUnit u` or `u : Rˣ`) preserves principal ideals `Ideal.span {u^k * d} = Ideal.span {d}`; applying to determinants (`det_three_unit_span_eq`, `det_fin_unit_span_eq`) proves that multiplying a 3×3 matrix/section by a unit `u` leaves its determinant divisor ideal unchanged — the exact algebraic analogue of "multiplying a section/determinant by a nonzero constant/unit does not change its zero divisor", complementing wave-1 Wronskian row-scaling nonzero equivalence.
  - In additive Pic class group `[AddCommGroup V]`, with `P` representing the `det P` line-bundle class (gaining `3 • n` under triple base twist), `E` representing the `det p_*` determinant class (also gaining `3 • n`), and `n` the base twist class, `MLineBundleClass_twist_three_invariant` and `R2_class_independent_of_twist` prove `MLineBundleClass (P + 3 • n) (E + 3 • n) = P - E` (i.e. `(P + 3 • n) - (E + 3 • n) = P - E` and `= P - E` independent of `n`) — directly proving the `R_2` determinant-difference class expression is independent of `n`. General `k` twist cancellation (`twist_k_cancel`) and `ℤ` scalar version (`twist_three_cancel_zsmul`) are also included.
- Missing geometric parts of `rem:3134`: sheaf projection formula and relative principal-parts twist isomorphism, identification of twisted jet map as `j ⊗ id_{p^* N}`, tensoring determinant maps on locally free sheaves to get unchanged zero scheme `Z(s_m)` (`R_m(X/S, L⊗p^*N) = R_m(X/S, L)` as divisors), invariance of cohomology-and-base-change and fibrewise jet stability hypotheses under twist, and global schematic-closure/`Pic(X/S)` representative independence (lines 3479–3488, 4145–4149).

## 3. 外部文献依赖接口清单（未形式化，供后续按需引入 PaperLib megatheorem 或复用 TauCeti API）

### 3.0 严格政策边界（必须遵守）

1. 本节列出的全部是论文调用的**外部经典文献定理或几何构造接口**（projection formula、曲线上 Riemann–Roch、局部自由与上同调基变换、Grauert 定理、Serre 对偶、光滑点完备局部环结构定理等），它们**不是** Birkar 在本论文中证明的新定理。
2. **本分支不引入任何 `megatheorem` 或自定义公理**（保持当前严格 CI 只放行 `propext, Classical.choice, Quot.sound` 不变，避免触发 `lake exe axioms` 账本切换流程）。
3. Birkar 本论文中的结果 `prop:2968`（`prop-relative-jet-divisors`）、`lem:6725`（`lem-wronskian`）、`cor:6858`（`cor-relative-wronskians`）以及 `rem:3134`（`rem-relative-jets-base-twist`）都是**本论文自身环境**，**永远不可 megatheorem**。特别注意：尽管行 6723 把 `lem-wronskian` 的计算背景引到 `\cite[Proposition~3.1]{Deopurkar-Patel}`（TeX 原文 `\cite[Proposition~3.1]{Deopurkar-Patel}` 已在行 6723 核实），`lem:6725` 本身仍是 Birkar 本论文的引理环境，必须真实证明，不得作为外部文献 megatheorem。
4. 后续若确实要为下述外部文献定理引入 PaperLib megatheorem，须由 **paper-owner 统一**按 AGENTS.md 流程办理：使用官方命令 `megatheorem name ...`（**不要**用 `@[megatheorem]` attribute，后者会报错）+ 经核对的精确文献出处与定理编号 + 切换 CI 公理账本到 `lake exe axioms --root Papers`（或 `--root Papers.arxiv_2612_25799`）+ 在 `formalization.yaml` `status.axioms` 登记 + 同步 `paper-map.json` `axiom_footprint` 并跑绿集成 CI。本报告不编造任何未核实的定理编号、Stacks tag 或许可证信息。

### 3.1 逐项外部依赖接口表（含上游服务的精确 TeX 行号 / 环境与已核实的 TauCeti / Mathlib API 线索）

说明：下列 TauCeti 模块路径（pin `v4.37.0`，commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`）与列出的标识符名称均已通过 `gh api` 读取对应源文件核实存在（仅核实了名称与模块位置；具体参数签名在调用前仍需打开对应源文件确认）。未在列出的标识符仅为模块路径建议，不冒充具体定理名。

#### 接口 E1：线丛/局部自由层的投影公式（projection formula）与行列式乘法性、三重扭转因子 `N^{⊗3}`
- **上游服务行号与环节**：
  - `rem:3134`（`rem-relative-jets-base-twist`，行 3134–3165）：行 **3141** 原文 `Indeed, the projection formula gives`，行 3142–3144 `p_*(L ⊗ p^* N) ≃ p_* L ⊗ N`；行 3155 “tensoring both sides ... does not change its determinantal divisor”。
  - `prop:2968`（`prop-relative-jet-divisors`，行 2968–3031）：`M_m = det P^m ⊗ (det p^* p_* L)^{-1}`（行 2985–2989）与结论 (3) 线丛公式中的 `(det p^* p_* L)^{-1}`（行 3024–3025）；以及把 `R_m` 写成只依赖 `A ∈ Pic(X/S)`（行 3157–3163）所依赖的 `det p_*` 扭转抵消。在 `R_2` 秩为 `3`（`r_{1,2} = 3`）时扭转行列式因子为 `N^{⊗3}`。
  - 下游依赖点：行 3479–3488（`D_m` 闭包与扭不变性）、行 4145–4149（函子性 `Φ_U` 与扭转计算）。
- **已核实 TauCeti 模块/标识符线索**：
  - `TauCeti.CategoryTheory.Monoidal.ProjectionFormula`（已核实含 `projectionFormula_inv_naturality`，monoidal 范畴投影公式抽象接口）；
  - `TauCeti.AlgebraicGeometry.LineBundle.TensorProduct`（线丛张量积，路径已核实）；
  - `TauCeti.AlgebraicGeometry.LineBundle.Pullback`、`TauCeti.AlgebraicGeometry.LineBundle.BaseChange`、`TauCeti.AlgebraicGeometry.LineBundle.Functoriality`、`TauCeti.AlgebraicGeometry.LineBundle.Monoidal`（拉回/基变换/函子性/幺半性模块路径均已核实存在于 `TauCeti/AlgebraicGeometry/LineBundle/` 目录，具体定理名待查阅）。
- **外部文献出处方向（供 paper-owner 核对后使用，具体编号/tag 待核实不预填）**：Stacks Project 关于投影公式（quasi-coherent sheaves 与 locally free / flat pullback 情形）与线丛行列式 (`det`) 在短正合列/张量积下乘法的章节；Hartshorne *Algebraic Geometry* 第 III 章 §6–§8 函子性与投影公式基础。

#### 接口 E2：光滑射影曲线上的 Riemann–Roch 定理与次数（以及 Del Pezzo 曲面上的 Riemann–Roch）
- **上游服务行号与环节**：
  - `cor:6858`（`cor-relative-wronskians`）：证明行 **6892–6895** 原文 `If the fibres have genus one and ℓ > 0, then Riemann–Roch gives h^0(𝒳_t, 𝒜_t) = ℓ`（这是最直接逐字引用 Riemann–Roch 的位置，推出 `h^0 = ℓ` 进而 `m + 1 = ℓ`、`m = ℓ - 1`、次数 `ℓ²`）。
  - `lem:6725`（`lem-wronskian`）：行 6727–6731 条件 `h^0(X, A) = m + 1`、genus `g`（行 6727）、次数公式 `(m+1)(deg A + m(g-1))`（行 6735–6736）与证明末 `R_m ~ r_{1,m} A + c_{1,m} K_X`、`deg K_X = 2g - 2`（行 6845–6854，其中 `deg K_X = 2g - 2` 依赖曲线次数/典范除子次数与 Serre 对偶/Riemann–Roch）。
  - `exa:6471`（Del Pezzo surfaces）：行 **6477** 原文 `then by Riemann-Roch h^0(S, -K_S) = e + 1`（光滑曲面上的表面 Riemann–Roch + `h^1 = h^2 = 0` 消失结论，属外部几何定理）。
  - 平滑平面三次应用（`deg A = 3`、`g = 1`、`h^0 = 3`、`m = 2`）：行 6730（`h^0 = m+1`）与行 6882、6892–6896 的数值链。平面曲线次数-亏格公式 `g = (3-1)(3-2)/2 = 1` 亦属经典曲线几何外部结论。
- **已核实 TauCeti 模块/标识符线索**：
  - `TauCeti.AlgebraicGeometry.Cohomology.Genus`（已核实含 `AlgebraicGeometry.Scheme.genus`、`genus_def`、`eulerCharBelow_trivial_eq_one_sub_genus`、`eulerCharBelow_trivial_eq_one_sub_genus_of_surjective`）；
  - `TauCeti.AlgebraicGeometry.LineBundle.SerreDuality`（已核实含 `finrank_cohomology_one_eq_finrank_cohomology_zero_tensor_dual`、`finrank_cohomology_zero_eq_genus_of_mk_eq_canonicalBundle`、`finrank_cohomology_one_eq_one_of_mk_eq_canonicalBundle`、`eulerDegree_canonicalBundle`）；
  - `TauCeti.AlgebraicGeometry.LineBundle.Degree`（已核实含 `eulerDegree`、`eulerDegree_eq_finrank_mul`、`exists_ne_zero_of_finrank_lt_eulerDegree`）与 `TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic`（已核实含 `eulerCharBelow`）；
  - 搜索核实说明：按名称 `RiemannRoch` 在 TauCeti 中搜索只命中 `TauCeti.FieldTheory.FunctionField.RiemannRoch.*`（函数域 Riemann–Roch，已核实存在的模块族）以及常扩张版本；在 `TauCeti/AlgebraicGeometry` 下未以 `RiemannRoch` 命名直接命中几何线丛 RR 定理，几何侧目前以 `eulerCharBelow` / `eulerDegree` / `genus` / Serre 对偶接口组合表达，复用前建议直接阅读上述 `Degree.lean`、`Genus.lean`、`SerreDuality.lean` 核实是否已拼出 `χ(L) = deg L + 1 - g`。
- **外部文献出处方向**：Hartshorne *Algebraic Geometry* IV §1（曲线 Riemann–Roch 定理，具体定理号待 paper-owner 核对后登记）与 II §8（微分/典范除子次数）；Del Pezzo 曲面的 Riemann–Roch（Hartshorne V §1 曲面 Riemann–Roch，具体定理号待核实）。

#### 接口 E3：`p_* L` 局部自由（Grauert 定理）、上同调与任意/平坦基变换交换
- **上游服务行号与环节**：
  - `prop:2968` 行 **2972**：`p_* L is locally free of rank r_{d,m} and its formation commutes with arbitrary base change`（命题输入假设本身由几何局部自由/基变换理论服务；同时命题证明内部也用到局部自由行列式与基变换相容，见行 3003–3015 基变换结论证明所引用的 `prop-relative-jet-divisors` 几何机制）。
  - `cor:6858` 行 **6866–6868**：`H := p_* O_𝒳(𝒜)` locally free of rank `m+1` 且 formation commutes with arbitrary base change，推出 `p` 是 `m`-jet stable family；证明行 **6886–6890** 应用 `prop-relative-jet-divisors` 得到相对有效 Cartier 除子并证明 flat 与 finite。
  - 其他上游相对 jet 环境同类基变换/上同调假设行（Python 全文检索核实）：行 2144、2160、2378、2779、2795、3342（`prop:3336` 相关）、3409、3614 等。
- **已核实 TauCeti 模块/标识符线索**：
  - `TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange`（已核实含 `bijective_cohomologyBaseChange_zero`（带 `Module.Flat` 等假设的 0 阶上同调基变换双射定理）、`cohomologyBaseChange`、`globalSectionsBaseChangeLinearEquiv`、`globalSectionsBaseChangeLinearEquiv_tmul`）；
  - `TauCeti.AlgebraicGeometry.Cohomology.Grauert`（已核实含 `projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber`、`rankAtStalk_cohomology_eq_finrank_cohomology_fiber`、`projective_cohomology_zero_of_isLocallyConstant_finrank_cohomology_one_fiber`、`bijective_cohomologyBaseChange_zero_of_isLocallyConstant` —— Grauert 局部自由/上同调局部常数推出局部自由与基变换）；
  - `TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange`（已核实含 `bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one`、`finrank_cohomology_zero_pullback_eq_finrank_fiber`、`isLocallyConstant_finrank_cohomology_zero_fiber`）；
  - 其他路径已核实存在、标识符待查阅的候选模块：`TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity`、`TauCeti.AlgebraicGeometry.Cohomology.BaseChange`、`TauCeti.AlgebraicGeometry.VectorBundle.Pushforward`（搜索结果与目录列表核实路径存在）。
- **外部文献出处方向**：Hartshorne *Algebraic Geometry* III Theorem 12.11 / Corollary 12.9（cohomology and base change / locally free pushforward 方向，具体编号须 paper-owner 核对书版后登记）；Stacks Project cohomology and base change（perfect / flat cohomology base change）与 Grauert 定理相关条目。

#### 接口 E4：光滑曲线上严格递增消去序（vanishing sequence）基的构造与基无关性
- **上游服务行号与环节**：`lem:6725` 陈述行 6738–6747（`a_0(x) < ... < a_m(x)`、`a_i(x) = ord_x(s_i)`、消去序独立于基的选择）与证明行 **6757–6762**（滤链 `H^0(X,A) ⊇ H^0(X,A-x) ⊇ H^0(X,A-2x) ⊇ ...`  successive quotients dimension ≤ 1）。支撑该滤链商维数 ≤ 1 的外部曲线事实（单点理想层/剩余域正合列给出每步维数下降 ≤ 1）属外部曲线层上同调几何。背景文献引用为行 6723 的 Deopurkar–Patel Proposition 3.1（但再次强调 `lem:6725` 本体不可 megatheorem）。
- **已核实 TauCeti 候选模块路径**（目录列表核实存在，具体定理标识符待查阅）：`TauCeti.AlgebraicGeometry.OrderOfVanishing`（目录 `TauCeti/AlgebraicGeometry/OrderOfVanishing` 已核实存在）、`TauCeti.AlgebraicGeometry.Curves.Nonspecial`、`TauCeti.AlgebraicGeometry.Curves.HighDegree`（模块路径已核实存在）。

#### 接口 E5：光滑点完备局部环结构定理（`O_{X,x}^∧ ≅ k[[z]]`）与主部商环形式 Taylor 识别
- **上游服务行号与环节**：`lem:6725` 证明行 **6767–6768**（`The completed local ring O_{X,x} is identified with k[[z]]`）与行 **6775–6788**（`X × X` 在 `(x,x)` 的完备局部环识别为 `k[[z_1,z_2]]`、对角理想由 `u = z_2 - z_1` 生成、主部模商环 `k[[z_1,z_2]]/(z_2-z_1)^{m+1} ≅ k[[z_1]][u]/(u^{m+1})` 以及 Taylor 展开模 `u^{m+1}` 的同余式，行 6789–6796）。外部依据是正则局部环完备化与 Cohen 结构定理（光滑点完备局部环为形式幂级数环）及形式幂级数代数恒等式。
- **已核实 Mathlib 模块路径**（pin `v4.37.0` commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` 目录核实）：`Mathlib.RingTheory.PowerSeries.Basic`（`Mathlib/RingTheory/PowerSeries/Basic.lean` 已核实存在）、`Mathlib.RingTheory.AdicCompletion.Basic`、`Mathlib.RingTheory.AdicCompletion.LocalRing`、`Mathlib.RingTheory.AdicCompletion.Completeness`（目录 `Mathlib/RingTheory/AdicCompletion/` 已核实含 `Basic.lean`、`LocalRing.lean`、`Completeness.lean` 等）。我们本批证明的 Taylor 系数/导数桥（`factorial_mul_taylor_coeff` 等）只用多项式 `Polynomial.taylor` 接口，不依赖这些外部定理。
- **外部文献出处方向**：Matsumura *Commutative Ring Theory* 正则局部环完备化与 Cohen 结构定理章节（具体定理号待 paper-owner 核对后登记）；Hartshorne *Algebraic Geometry* I §5 / II 节光滑点局部环与完备化相关讨论（具体编号待核实）。

#### 接口 E6：局部自由层张量线丛后行列式乘法 `det(V ⊗ L) ≅ det(V) ⊗ L^{⊗ rank V}`（用于 `P^m` 扭转与 `det j` 张量 `id`）
- **上游服务行号与环节**：`rem:3134` 行 **3145–3155**（`P_{X/S}^m(L ⊗ p^* N) ≅ P_{X/S}^m(L) ⊗ p^* N`、新射为 `j ⊗ id_{p^* N}`、张量同一线丛不改变行列式除子）；`prop:2968` 行 **2985–2993**（`M_m` 与 `s_m = det j` 的行列式线丛定义）。
- **已有纯代数桥与后续接口**：我们本批与 wave 1 已用矩阵行列式缩放（`Matrix.det_smul`）、单位理想不变性以及行缩放非零等价给出了矩阵层面的精确代数内核；向量丛/局部自由层版本 `det(V ⊗ L)` 的行列式张量公式仍属外部几何/层行列式接口（相对主部层 `P^m_{X/S}(L)` 的局部自由秩 `r_{d,m}` 与行列式构造亦依赖层行列式理论）。可优先查阅 Mathlib `LinearMap.det` / `LinearMap.det_conj` / exterior power 行列式 API（本仓库已合并模块 `Papers/arxiv_2612_25799/CokernelAlgebraFitting.lean` 中已在 `Module.Free`/`Module.Finite` 假设下使用 `LinearMap.det` 与 `LinearMap.fittingIdeal_coker_zero_eq_span_det`，编译已通过）以及 TauCeti `TauCeti.AlgebraicGeometry.LineBundle.BaseChange`、`TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage`（目录 `HigherDirectImage` 已在 `Cohomology` 列表核实存在）。

## 4. 当前 `paper-map.json` 状态对照与 wave-2 建议（不直接修改 `paper-map.json`）

### 4.1 Wave-1 已在我们合并后由 `paper-owner` 同步到 `main` 的实际状态（动态读取当前 `paper-map.json`）

| Unit `id` | `unit_type` / `content_kind` | 当前 `status` | `worker` | 当前 `lean_declarations` 数量 | `reviewer` |
|---|---|---|---|---:|---|
| `display_block:363` | `display_block` / `definition` | `formalized` | `JetNumerics` | 2 | `None` |
| `display_block:2632` | `display_block` / `definition` | `formalized` | `JetNumerics` | 2 | `None` |
| `display_block:4733` | `display_block` / `equation` | `proved` | `JetNumerics` | 2 | `paper-owner-faithfulness-review` |
| `display_block:6436` | `display_block` / `equation` | `proved` | `JetNumerics` | 4 | `paper-owner-faithfulness-review` |
| `display_block:6816` | `display_block` / `equation` | `proved` | `JetNumerics` | 3 | `paper-owner-faithfulness-review` |
| `prop:4446` | `theorem_env` / `theorem` | `in_progress` | `JetNumerics` | 9 | `None` |
| `exa:6471` | `theorem_env` / `theorem` | `in_progress` | `JetNumerics` | 21 | `None` |
| `lem:6725` | `theorem_env` / `theorem` | `in_progress` | `JetNumerics` | 51 | `None` |
| `cor:6858` | `theorem_env` / `theorem` | `in_progress` | `JetNumerics` | 18 | `None` |
| `prop:3336` | `theorem_env` / `theorem` | `in_progress` | `JetNumerics` | 4 | `None` |
| `prose_block:4903` | `prose_block` / `prose_unreviewed` | `in_progress` | `JetNumerics` | 1 | `None` |
| `prose_block:2637` | `prose_block` / `prose_unreviewed` | `in_progress` | `JetNumerics` | 2 | `None` |

当前 `paper-map.json` `stats` 中 headline 指标：`theorems_proved = 0/61`，`theorems_in_progress = 8`，`definitions_formalized = 2/134`，`equations_proved = 3/403`，`prose_connective_reviewed = 0`。

### 4.2 Wave-2 纯代数建议（仅供 `paper-owner` 在集成时同步；本分支不改 `paper-map.json`）

1. `prop:2968`：从 `unmapped` 改为 `status: "in_progress"`，`worker: "JetNumerics"`，`lean_declarations` 设为下面的 JSON 列表（纯系数模型部分；整体几何未证）。
   ```json
   [
     "Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle",
     "Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle_eq_add_neg",
     "Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle_eq_Rlin_sub",
     "Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle_one_two",
     "Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass",
     "Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass_eq_add_neg",
     "Papers.arxiv_2612_25799.JetNumerics.RclassLineBundleRat",
     "Papers.arxiv_2612_25799.JetNumerics.RclassLineBundleRat_factor_c",
     "Papers.arxiv_2612_25799.JetNumerics.RclassLineBundleRat_factor_r"
   ]
   ```
2. `rem:3134`（`rem-relative-jets-base-twist`）：从 `unmapped` 改为 `status: "in_progress"`，`worker: "JetNumerics"`，`lean_declarations` 设为下面的 JSON 列表（纯矩阵/理想/类群扭转代数部分；整体几何未证）。
   ```json
   [
     "Papers.arxiv_2612_25799.JetNumerics.det_smul_fin",
     "Papers.arxiv_2612_25799.JetNumerics.det_smul_three",
     "Papers.arxiv_2612_25799.JetNumerics.det_smul_card_three",
     "Papers.arxiv_2612_25799.JetNumerics.unit_pow_span_eq",
     "Papers.arxiv_2612_25799.JetNumerics.units_pow_span_eq",
     "Papers.arxiv_2612_25799.JetNumerics.det_three_unit_span_eq",
     "Papers.arxiv_2612_25799.JetNumerics.det_fin_unit_span_eq",
     "Papers.arxiv_2612_25799.JetNumerics.twist_three_cancel",
     "Papers.arxiv_2612_25799.JetNumerics.twist_k_cancel",
     "Papers.arxiv_2612_25799.JetNumerics.twist_three_cancel_zsmul",
     "Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass",
     "Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass_eq_add_neg",
     "Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass_twist_three_invariant",
     "Papers.arxiv_2612_25799.JetNumerics.R2_class_independent_of_twist"
   ]
   ```
3. `lem:6725`：保持 `status: "in_progress"` **不变**，仅在现有 `lean_declarations` 基础上**追加（取并集）**下面 9 个新全名（不删除已有声明）：
   ```json
   [
     "Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq",
     "Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_zero",
     "Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_one",
     "Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_two",
     "Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_range_sum",
     "Papers.arxiv_2612_25799.JetNumerics.planeCubic_wronskianMultiplicity_nat",
     "Papers.arxiv_2612_25799.JetNumerics.planeCubic_vanishing_sequence_mem",
     "Papers.arxiv_2612_25799.JetNumerics.klt_mult_t_bound",
     "Papers.arxiv_2612_25799.JetNumerics.planeCubic_klt_t_bound"
   ]
   ```
4. `cor:6858`、`exa:6471`、`prop:4446`、`prop:3336`：保持现有 `in_progress` 状态与现有 `lean_declarations` 不变（wave 2 对 `prop:2968` 与扭转的补充已在对应新项列出，若希望交叉引用也可追加，但非必需）。

### 4.3 建议方案的原地内存策略与指标模拟验证（纯 Python，零仓库文件写入）

- 运行了当前 `scripts/source_partition.py` 的 `validate_units_policy` 与 `compute_stats`（对本地 TeX 源），把上述 1–3 建议应用到内存中的 `units` 副本，全部断言通过。
- 模拟指标前后对比：
  - `theorems_proved`: 0 -> 0（不变，0 个 `theorem_env` 被虚报为 proved）
  - `theorems_in_progress`: 8 -> 10（增加 `prop:2968` 与 `rem:3134` 两个 `in_progress`；`lem:6725` 只是追加 `lean_declarations` 不改变计数）
  - `definitions_formalized`: 2 -> 2（不变）
  - `equations_proved`: 3 -> 3（不变）
  - `prose_connective_reviewed`: 0 -> 0（不变）
- 因此 `scripts/verify_repo.py` 强制的四个 headline 指标文本行/YAML 块（`theorems_proved`、`definitions_formalized`、`equations_proved`、`prose_connective_reviewed`）数值均不变（`theorems_in_progress` 只出现在 `paper-map.json` `stats` 内，不在那四行 headline 文本中，不过 paper-owner 集成时仍应核对其余字段如 `definitions_in_progress`/`theorems_unmapped` 是否由 `compute_stats` 自动重算写入 `paper-map.json` `stats` 并保持 `paper-map.json` `stats` 与 `compute_stats` 完全一致）。

## 5. Wave-2 全部 30 个新 `def` / `theorem` 完整全名清单

全部位于新文件 `Papers/arxiv_2612_25799/JetNumericsTwisting.lean`（模块 `Papers.arxiv_2612_25799.JetNumericsTwisting`），声明命名空间为 `Papers.arxiv_2612_25799.JetNumerics`：

| 类别 | 完整全名 | 一句话说明 |
|---|---|---|
| `def` | `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle` | Defines additive Pic class model `r_{d,m} • L + c_{d,m} • K - M` with `- M` for the negative exponent `(det p^* p_* L)^{-1}` (lines 2988, 3025). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle_eq_add_neg` | Shows `- M` equals additive inverse `+ (-M)` for the inverse line bundle factor. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle_eq_Rlin_sub` | Connects `RclassLineBundle` to `Rlin` minus the `det` line bundle class `M`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundle_one_two` | Curve `d=1, m=2` instance: `RclassLineBundle 1 2 L K M = 3 • L + 3 • K - M`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass` | Defines additive model `Pdet - E` of `M_m = det P^m ⊗ (det p^* p_* L)^{-1}` (lines 2983–2989). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass_eq_add_neg` | Writes `MLineBundleClass` as `Pdet + (-E)` representing tensoring with inverse line bundle. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundleRat` | Rational `Module ℚ` scalar version of the `prop:2968` line-bundle class model. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundleRat_factor_c` | Factors out `c_{d,m}` over `Module ℚ` with explicit denominator nonzero hypothesis `c_{d,m} ≠ 0`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.RclassLineBundleRat_factor_r` | Factors out `r_{d,m}` over `Module ℚ` unconditionally using `r_{d,m} > 0`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_smul_fin` | Proves `det (u • A) = u^n * det A` for `Fin n` matrices over a commutative ring. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_smul_three` | Proves 3×3 determinant scaling `det (u • A) = u^3 * det A` (rank-3 cubic twist factor). |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_smul_card_three` | General index version of 3×3 determinant scaling when `Fintype.card ι = 3`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.unit_pow_span_eq` | Proves `Ideal.span {u^k * d} = Ideal.span {d}` for unit `u` and any `k`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.units_pow_span_eq` | Units-type `u : Rˣ` version of principal ideal invariance under `u^k` scaling. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_three_unit_span_eq` | Shows scaling a 3×3 matrix by a unit leaves its determinant principal ideal unchanged. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.det_fin_unit_span_eq` | General `Fin n` determinant principal ideal invariance under unit matrix scaling. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.twist_three_cancel` | Cube twist cancellation `(P + 3 • n) - (E + 3 • n) = P - E` in an additive commutative group. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.twist_k_cancel` | General `k`-fold twist cancellation `(P + k • n) - (E + k • n) = P - E`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.twist_three_cancel_zsmul` | Integer-scalar `(3 : ℤ) • n` version of triple twist cancellation. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.MLineBundleClass_twist_three_invariant` | Shows `M_m` determinant difference class invariant under common triple twist `3 • n`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.R2_class_independent_of_twist` | States `R_2` determinant difference class after triple twist equals `P - E` independent of `n`. |
| `def` | `Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq` | Defines natural-index parameter sequence `a i` for `(0, 1, n)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_zero` | Value `planeCubicNatSeq n 0 = 0`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_one` | Value `planeCubicNatSeq n 1 = 1`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_two` | Value `planeCubicNatSeq n 2 = n`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubicNatSeq_range_sum` | Computes `∑_{i ∈ range 3} (a i - i) = n - 2` for `(0,1,n)`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubic_wronskianMultiplicity_nat` | Instance of general `wronskianMultiplicity` at `m = 2` for `(0,1,n)` equal to `n - 2`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubic_vanishing_sequence_mem` | Bundles `StrictMono`, `range 3` sum, `m=2` multiplicity, and `n-2 ∈ {0,1}` for `n ∈ {2,3}`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.klt_mult_t_bound` | Proves `0 ≤ t * mult < 1` for `0 < t < 1` and multiplicity `mult ∈ {0,1}`. |
| `theorem` | `Papers.arxiv_2612_25799.JetNumerics.planeCubic_klt_t_bound` | Specializes small `t < 1` klt numeric bound to `n ∈ {2,3}` and multiplicity `n - 2`. |

## 6. Wave-1 已并入 `main` 的 126 个声明完整清单（已在 `main` 上，供完整性核对）

### `Papers/arxiv_2612_25799/JetNumerics.lean`（模块 `Papers.arxiv_2612_25799.JetNumerics`，47 个声明）

- `def` `Papers.arxiv_2612_25799.JetNumerics.r` — Defines the jet rank coefficient `r_{d,m} = binom(d+m, d)`.
- `def` `Papers.arxiv_2612_25799.JetNumerics.c` — Defines the jet correction coefficient `c_{d,m} = binom(d+m, d+1)`.
- `def` `Papers.arxiv_2612_25799.JetNumerics.q` — Defines the anticanonical coefficient `q_{d,m} = r_{d,m} - c_{d,m}` as an integer.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_pos` — Proves `0 < r d m` for all natural `d, m`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_eq_choose_right` — Symmetry form `r d m = (d+m).choose m`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_eq_choose_pred` — For `1 <= m`, `c d m = (d+m).choose (m-1)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_add_c_eq_c_succ` — Pascal recursion `r d m + c d m = c d (m+1)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.pascal_choose` — Raw binomial Pascal identity `choose(d+m,d) + choose(d+m,d+1) = choose(d+m+1,d+1)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_succ_eq_choose_right` — Symmetric form `c d (m+1) = (d+m+1).choose m`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.mul_r_eq` — Proves `m * r d m = (d+1) * c d m` in natural numbers for all `d, m` (line 4904).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_d_zero` — Base case `r d 0 = 1` (line 2637).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_d_zero` — Base case `c d 0 = 0` (line 2637).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_d_zero` — Base value `q d 0 = 1`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.sum_range_choose_eq_choose` — Hockey-stick sum `sum_{i<m} choose(d+i, d) = choose(d+m, d+1)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.sum_range_choose_eq_c` — Hockey-stick sum stated as `sum_{i<m} choose(d+i, d) = c d m` (line 4734).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.sum_Icc_one_sub_choose_eq_c` — One-based hockey-stick sum `sum_{i=1}^m choose(d+(i-1), d) = c_{d,m}`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.sum_Icc_one_paper_form` — Literal paper line 4734 sum `sum_{i=1}^m choose(d+i-1, d) = c_{d,m}` over `Finset.Icc 1 m`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_one` — Curve specialisation `r 1 m = m + 1`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_two_eq` — Surface specialisation `r 2 m = (m+2).choose 2` (line 6483).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_one_eq_choose_two` — Curve coefficient form `c 1 m = (m+1).choose 2`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.two_mul_c_one` — Division-free quadratic formula `2 * c 1 m = m * (m+1)` (line 6853).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_one_eq_div` — Natural division formula `c 1 m = m * (m+1) / 2`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_one_one` — Small value `r 1 1 = 2`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_one_one` — Small value `c 1 1 = 1`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_one_two` — Small value `r 1 2 = 3` (degree-3 rank on curves at order 2).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_one_two` — Small value `c 1 2 = 3`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_cast_rat` — Cast lemma `(q d m : Q) = (r d m : Q) - (c d m : Q)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.mul_q_eq` — Integer identity `(d+1) * q d m = (d+1-m) * r d m` without division.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_eq_formula_rat` — Closed form `r - c = ((d+1-m)/(d+1)) * binom(d+m,d)` in `Q` (line 6441).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_cast_eq_formula_rat` — Closed form `(q d m : Q) = ((d+1-m)/(d+1)) * (r d m : Q)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_display_bundle_rat` — Bundles both equalities of the `q_{d,m}` display (lines 6437-6441) over `Q`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_eq_c_self_succ` — Special symmetry `r d (d+1) = c d (d+1)` (lines 6444, 6450).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_eq_zero_self_succ` — Vanishing `q d (d+1) = 0` (line 6444).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_eq_zero_iff` — Exact vanishing criterion `q d m = 0 <-> m = d + 1`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_pos_iff` — Exact positivity criterion `0 < q d m <-> m <= d`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_lt_r_iff` — Exact strict inequality `c d m < r d m <-> m <= d`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_pos_of_le` — Corollary: `m <= d` implies `0 < q d m`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_lt_r_of_le` — Corollary: `m <= d` implies `c d m < r d m`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_pos_of_one_le_le` — Requested form: `1 <= m` and `m <= d` imply `0 < q d m` (line 6444).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_lt_r_of_one_le_le` — Requested form: `1 <= m` and `m <= d` imply `c d m < r d m`.
- `def` `Papers.arxiv_2612_25799.JetNumerics.Rlin` — Coefficient linear combination `R_m = r_{d,m} * A + c_{d,m} * K` via `nsmul` in an `AddCommGroup`.
- `def` `Papers.arxiv_2612_25799.JetNumerics.Dlin` — Coefficient linear combination `D_m = R_m + c_{d,m} * B` via `nsmul` (line 3358).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.Dlin_sub_eq` — Natural-scalar linear identity `D_m - c_{d,m}(K+B) = r_{d,m} A` (line 3379).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.D_sub_eq_zsmul` — Integer-scalar linear identity `D - c_{d,m}(K+B) = r_{d,m} A` given `R = r A + c K`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.anticanonical_zsmul` — Anticanonical linear combination `r*(-v) + c*v = q_{d,m}*(-v)` over `Z`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.Rlin_one_two` — Curve `m = 2` coefficient combination `Rlin 1 2 A K = 3 * A + 3 * K`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.coeff_pair_one_two` — Coefficient pair `(r 1 2, c 1 2) = (3, 3)`.

### `Papers/arxiv_2612_25799/JetNumericsWronskian.lean`（模块 `Papers.arxiv_2612_25799.JetNumericsWronskian`，46 个声明）

- `theorem` `Papers.arxiv_2612_25799.JetNumerics.le_of_strictMono_nat` — Strictly increasing `a : N -> N` satisfies `i <= a i` (`StrictMono.le_apply`).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.fin_val_le_of_strictMono` — Strictly increasing `a : Fin (m+1) -> N` satisfies `(i : N) <= a i`.
- `def` `Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicity` — Defines Wronskian multiplicity `sum_{i=0}^m (a i - i)` over `range (m+1)` in `N`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicity_eq_sub` — Natural `tsub` sum identity `sum (a i - i) = sum a_i - sum i` using `i <= a i`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.sum_wronskianMultiplicity_int` — Untruncated integer sum identity `sum (a i - i) = sum a_i - sum i` over `range (m+1)`.
- `def` `Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicityFin` — Defines Wronskian multiplicity for sequences indexed by `Fin (m+1)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.wronskianMultiplicityFin_eq_sub` — Natural `tsub` sum formula for `Fin (m+1)`-indexed strictly monotone sequences.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.sum_fin_wronskianMultiplicity_int` — Integer sum difference formula for `Fin (m+1)`-indexed sequences.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_int` — Integer identity `(m+1)(l + m(g-1)) = r_{1,m} l + c_{1,m}(2g-2)` (lines 6735-6736).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_rat` — Rational version of `(m+1)(l + m(g-1)) = r_{1,m} l + c_{1,m}(2g-2)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.deg_Rlin_rat` — For `deg : V ->+ Q`, `deg (Rlin d m A K) = r_{d,m} deg A + c_{d,m} deg K`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.deg_Rlin_curve_formula` — Curve degree formula `deg (Rlin 1 m A K) = (m+1)(l + m(g-1))` from `deg A = l`, `deg K = 2g-2`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.genus_one_m_eq_pred` — Genus-one parameter relation: `m + 1 = l` implies `m = l - 1` in `N` (line 6896).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.genus_one_m_eq_pred_int` — Integer version `(m : Z) = l - 1` from `(m : Z) + 1 = l`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_genus_one_int` — Genus-one degree `(m+1)(l + m(1-1)) = l^2` over `Z` from `m+1 = l`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.wronskian_degree_genus_one_rat` — Genus-one degree `(m+1)(l + m(1-1)) = l^2` over `Q` from `m+1 = l`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.wronskian_rc_degree_genus_one_int` — Genus-one `r_{1,m} l + c_{1,m}(2*1-2) = l^2` over `Z`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.genus_one_ell_three_m` — From `m + 1 = 3` deduces `m = 2`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.wronskian_genus_one_ell_three_int` — Explicit `ell = 3` case: `r_{1,2}*3 + c_{1,2}*(2*1-2) = 3^2` in `Z` (equals 9).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.wronskian_genus_one_ell_three_rat` — Explicit `ell = 3` case in `Q`: Wronskian degree expression equals `3^2 = 9`.
- `def` `Papers.arxiv_2612_25799.JetNumerics.descFact` — Defines descending factorial polynomial value `descFact x i = prod_{k<i} (x - k)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.descPochhammer_eval_eq_descFact` — Connects `descFact` with Mathlib `descPochhammer K i` evaluation.
- `def` `Papers.arxiv_2612_25799.JetNumerics.descMat` — Defines unscaled falling-factorial matrix `(descFact (v j) i)_{i,j}`.
- `def` `Papers.arxiv_2612_25799.JetNumerics.binomMat` — Defines binomial Wronskian matrix `(binom(a j, i))_{i,j}` over a field.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.det_descMat` — Proves `det (descMat v) = det (Matrix.vandermonde v)` via monic polynomial matrix theorem.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.det_descMat_ne_zero_of_injective` — Nonzero determinant of `descMat v` whenever `v` is injective.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.injective_cast_strictMono` — Strictly increasing natural `a` maps to injective `v j = (a j : K)` in a CharZero field.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.det_descMat_ne_zero_of_strictMono` — CharZero nonvanishing of `det (descMat ((a j : K)))` for strictly increasing `a`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.binomMat_eq_rowScale_descMat` — Entrywise row scaling `binom(a_j, i) = (i!)^{-1} * descFact (a_j) i`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.det_binomMat_eq_prod_inv_fact_mul_vandermonde` — Determinant factorisation `det binomMat = (prod (i!)^{-1}) * det Vandermonde`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.det_binomMat_eq_vandermonde_prod` — Explicit product form over pairs `i < j` (`j in Finset.Ioi i`) matching lines 6817-6820.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.det_binomMat_eq_prod_div_vandermonde` — Exact quotient Vandermonde formula `det binomMat = (prod_{i<j}(a_j-a_i)) / (prod i!)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.prod_inv_factorial_ne_zero` — The row-scaling product `prod_{i<n} ((i! : K)^{-1})` is nonzero in a CharZero field.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.det_binomMat_ne_zero_of_strictMono` — CharZero nonvanishing of `det (binomMat a)` for strictly increasing `a` (lines 6833-6834).
- `def` `Papers.arxiv_2612_25799.JetNumerics.scaleRows` — Defines row scaling matrix product `Matrix.diagonal d * M`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.scaleRows_apply` — Entrywise formula `scaleRows d M i j = d i * M i j`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.det_scaleRows` — Determinant scaling formula `det (scaleRows d M) = (prod d) * det M`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.det_scaleRows_ne_zero_iff` — Row scaling by nonzero factors preserves `det != 0` (iff).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.det_invFact_scaleRows_ne_zero_iff` — Factorial row scaling by `(i!)^{-1}` preserves determinant nonvanishing (iff).
- `def` `Papers.arxiv_2612_25799.JetNumerics.wronskianMat` — Defines classical Wronskian matrix `((derivative^[i]) (f j)).eval z`.
- `def` `Papers.arxiv_2612_25799.JetNumerics.jetMat` — Defines normalised jet evaluation matrix with row factors `(i!)^{-1}`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.jetMat_entry` — Entrywise formula for `jetMat f z i j` as `(i!)^{-1}` times iterated derivative at `z`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.factorial_mul_taylor_coeff` — Proves `i! * (f.taylor z).coeff i = ((derivative^[i]) f).eval z` (line 6794).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.taylor_coeff_eq_inv_factorial_mul_deriv` — Proves `(f.taylor z).coeff i = (i!)^{-1} * (d^i f)(z)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.jetMat_entry_eq_taylor_coeff` — Identifies each `jetMat` entry with the Taylor coefficient `(f_j.taylor z).coeff i`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.det_jetMat_ne_zero_iff_det_wronskianMat` — Jet evaluation determinant nonzero iff classical Wronskian determinant nonzero (lines 6837-6843).

### `Papers/arxiv_2612_25799/JetNumericsExamples.lean`（模块 `Papers.arxiv_2612_25799.JetNumericsExamples`，33 个声明）

- `theorem` `Papers.arxiv_2612_25799.JetNumerics.delPezzo_r_two` — Del Pezzo rank formula `r 2 m = (m+2).choose 2` (line 6483).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_two_one` — Numeric value `r 2 1 = 3`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_two_one` — Numeric value `c 2 1 = 1`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_two_two` — Numeric value `r 2 2 = 6` (line 6504).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_two_two` — Numeric value `c 2 2 = 4`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.r_two_three` — Numeric value `r 2 3 = 10`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.c_two_three` — Numeric value `c 2 3 = 10`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_two_three` — Numeric vanishing coefficient `q 2 3 = 0` (lines 6528-6530).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_two_one` — Numeric value `q 2 1 = 2`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.q_two_two` — Numeric value `q 2 2 = 2`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.delPezzo_rank_eq_cases` — Given `e <= 9`, `1 <= m`, and `e+1 = r 2 m`, proves `(e,m)` is one of the three listed pairs.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.delPezzo_rank_eq_iff` — Exact iff for `e + 1 = r 2 m` under `1 <= e <= 9` and `1 <= m` (lines 6485-6488).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.delPezzo_rank_eq_pair_cases` — Ordered-pair form of the three Del Pezzo solutions `(e, m)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg2_R1_nsmul` — Coefficient identity `3*(-v) + 1*v = 2*(-v)` for degree-2 Del Pezzo `R_1` (line 6496).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg2_R1_Rlin` — `Rlin 2 1 (-v) v = 2 * (-v)` from general `r` and `c` definitions.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg2_R1_zsmul` — Integer-scalar form `r_{2,1}*(-v) + c_{2,1}*v = 2*(-v)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg5_R2_nsmul` — Coefficient identity `6*(-v) + 4*v = 2*(-v)` for degree-5 Del Pezzo `R_2` (lines 6504, 6523).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg5_R2_Rlin` — `Rlin 2 2 (-v) v = 2 * (-v)` from general `r` and `c` definitions.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg9_R3_Rlin_zero` — Degree-9 case coefficient vanishing `Rlin 2 3 (-v) v = 0` (line 6530 coefficient shadow).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.delPezzo_deg9_anticanonical_zsmul_zero` — Integer-scalar anticanonical combination vanishes at `m = 3` via `q_{2,3} = 0`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.projSpace_jet_vanishing_coeff` — Bundled `r_{d,d+1} = c_{d,d+1}` and `q_{d,d+1} = 0` vanishing criterion (prop:4446 numerical part).
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.projSpace_jet_q_vanishing_iff` — Exact `q_{d,m}` vanishing criterion `m = d + 1`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.genus_one_degree_sq_nat` — Natural-number genus-one degree `l^2` from `m + 1 = l` and `1 <= l`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.curve_R2_coeff_and_degree` — Curve `R_2` combination `3*A + 3*K` and degree `3*l + 3*(2g-2)` under `deg` hom.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.genus_one_ell_three_R2_degree` — End-to-end check: at `l = 3, g = 1`, `R_2 = 3A + 3K` and `deg R_2 = 3^2 = 9`.
- `def` `Papers.arxiv_2612_25799.JetNumerics.planeCubicSeq` — Defines plane-cubic vanishing sequence `(0, 1, n)` as a `Fin 3 -> N` function.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.planeCubicSeq_zero` — First entry of plane-cubic sequence `(0,1,n)` is `0`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.planeCubicSeq_one` — Second entry of plane-cubic sequence `(0,1,n)` is `1`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.planeCubicSeq_two` — Third entry of plane-cubic sequence `(0,1,n)` is `n`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.planeCubicSeq_strictMono` — Proves `(0,1,n)` is strictly monotone on `Fin 3` when `2 <= n`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.planeCubic_multiplicityFin` — Computes Wronskian multiplicity of `(0,1,n)` as `n - 2` in `N`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.planeCubic_multiplicity_nonflex` — Computes multiplicity `0` for the non-flex parameter `n = 2`, sequence `(0,1,2)`.
- `theorem` `Papers.arxiv_2612_25799.JetNumerics.planeCubic_multiplicity_flex` — Computes multiplicity `1` for the flex parameter `n = 3`, sequence `(0,1,3)`.

