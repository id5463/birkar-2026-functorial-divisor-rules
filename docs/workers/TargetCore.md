# Worker TargetCore 报告（原稿行 735–1068 prose 结构与体积多项式变换）

- **作者角色**：Worker TargetCore（独立于 paper-owner 与其他 worker 的章节证明 worker）。
- **PR**：https://github.com/id5463/birkar-2026-functorial-divisor-rules/pull/5 （分支 `worker/target-core` → `main`，未自行 merge）。
- **代码阶段绿色 head SHA**：`cd9405b399ba4d32bfa069b7dc5c0056422fd336`（对应云端绿色 run：https://github.com/id5463/birkar-2026-functorial-divisor-rules/actions/runs/50993217651）。
- **许可与公理合规**：本仓库原创代码 MITNC-1.0；未复制任何 `.tex`、`.pdf` 或 `.source/` 文件；未使用外部 megatheorem；未自定义公理；零占位证明、零 `native_decide`。所有定理仅依赖标准公理 `propext, Classical.choice, Quot.sound`（由 CI 严格 `axiom-audit` 验证）。
- **文件改动范围**：仅新增 `Papers/arxiv_2612_25799/TargetCoreData.lean`、`TargetCoreVolume.lean`、`TargetCoreModels.lean`、`TargetCoreRules.lean` 以及本报告 `docs/workers/TargetCore.md`；未修改任何禁止文件（`paper-map.json`、`proof-manifest.json` 等均由 paper-owner 统一处理）。

## 1. 接口化方法与非 `True` 保证

- 尚未形式化的外部几何概念（projective connected slc、slc pair、semi-ample contraction、Mumford class / `MCl`、ample over `Z`、relative Mumford divisor、局部稳定、`Q`-Cartier、lc/klt、effective、divisorial pullback）全部集中在 `GeometryTheory` 的 **14 个真实 `Prop` 谓词字段 + 1 个逻辑蕴含字段 `lc_of_klt`** 中，外加 `ModelData` / `FamilyData` / `StableFamilyData` 中的真实类型数据。
- 所有代数条件均用 Lean/Mathlib 真实运算与谓词表达：
  - 边界系数属于 `Φ_c`：`∀ q ∈ Bcoeffs, q ∈ coeffSet Ξ.c`（真实 `Set ℚ` 子集成员）；
  - `c′ > 0`：`0 < cp`；`c / c′ ∈ ℤ_{≥0}`：`∃ n : ℤ, 0 ≤ n ∧ c / cp = (n : ℚ)`，并证明其与 `c ∈ coeffSet cp` 在 `0 < cp` 下充要等价；
  - `Γ ⊂ ℚ_{>0}` 有限：`Gamma : Finset ℚ` + `∀ v ∈ Gamma, 0 < v`；
  - `B = c • M`、`D = c′ • N`：`[AddCommGroup Div] [Module ℚ Div]` 下的真实等式；
  - `0 < t ≪ 1`：`∃ ε : ℚ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, ...`；
  - “每个充分小有理 `t ≥ 0`”（行 970–971）：`∃ ε : ℚ, 0 < ε ∧ ∀ t ∈ Set.Ico 0 ε, ...`（精确使用 `Ico` 包含 `t = 0`）；
  - `K_X + B ≡ 0` 的模型特例：真实等式 `m.KX + m.B = 0`。
- **可满足性见证（每个文件均有非空参数实例）**：`GeometryTheory` 的具体实例 `toyGeometryTheory` 取载体 `ℚ`，谓词为真实非平凡数学谓词（区间不等式、自然数整数表示 `∃ n : ℕ, q = n`、严格正性、等式 `b′ = b`），并用 `toyLC_not_everywhere_true`、`toyKlt_not_everywhere_true` 显式证明谓词并非恒真。每个文件都有完整结构值的实例与成员证明（见下表实例定理）。

## 2. `prose_blocks` 与环境项覆盖对照（诚实区分完整/部分覆盖）

| paper-map id | 行范围 | 对应 Lean 定义/定理（完整命名空间 `Papers.arxiv_2612_25799.TargetCore.*`） | 覆盖状态与诚实说明 |
|---|---|---|---|
| `prose:735-780` | 735–780 | `NumericalData`；`coeffSet` 代数引理；`GeometryTheory`、`ModelData`、`PolarisedMinimalMember`、`ZeroDimFibreConvention`、`PolarisedMinimalModel` 及 7 个成员/约定投影定理；CY 体积定理 `cy_sigma_eq_poly_of_small_t`、`cy_sigma_natDegree`、`cy_sigma_eval_pos`、`sigma_eq_targetPoly_of_CY`、`sigma_eval_eventually_of_CY`、`volGlobal_eq_of_volPoly_eq`、`cy_vol_mem_Gamma_and_sigma`；非空小模型 `toyModelData_member`、`toyPolarisedMinimalModel`、`toyModelCY_member`、`toy_CY_volume_conclusions` | **类型/成员谓词/代数与数值部分完整形式化**（接口化外部几何谓词 + 已证代数、体积多项式与 CY 推论，含非平凡可满足性见证）。若按“整段论文数学论断包含外部 slc/Mumford 几何理论本身”的严格口径，外部几何谓词是接口参数而非从代数几何基础推出，故建议标为 `in_progress`（接口化定义 + 已证代数/成员部分；外部几何为接口参数而非从代数几何基础推出）。 |
| `prose:785-838` | 785–838 | `FamilyData`、`FamilyMemberPred`（及 `boundary_eq_smul`、`fibres_mem`）、`FamilyIsomorphism`、`FamilyIsoPreserving`、`FamilyIsomorphism.id`/`comp` 及 `familyIsoPreserving_id`/`comp`、`Subfunctor`（含 `pullback_mem`、`iter_pullback_mem`）、`subfunctorInter`（及 `subfunctorInter_mem_iff`）、`LCFamilyMem`、`KltFamilyMem`、`KltFamilyMem.toLC`、`subfunctorLC`、`subfunctorKlt`（及 `*_mem_iff`）、非空实例 `toyFamilyMember`、`toyFamilyIsoPreserving`、`toyLCSubfunctor_mem`、`toyKltSubfunctor_mem`、`toyInterSubfunctor_mem` | **部分覆盖（接口化）**。行 785–805 族数据/成员谓词、行 805 同构保持条件、行 818–824 子函子定义与拉回封闭、行 831–837 `lc`/`klt` 子函子定义与 `klt → lc` 均已建立并有小模型见证。**未覆盖**：行 806–816 在整个约化局部 Noether 概形范畴 `Sch^{red,ln}_k` 上的完整反变函子范畴论构造与所有态射自然性、行 825–829 `𝔉^{gpd}` 完整群胚（groupoid）定义、行 841–859 的 étale sheafification/stackification（属于额外段落；相关环境 `lem:862` `lem-etale-sheafification-coarse` 未证、保持 `unmapped`）。 |
| `prose:938-981` | 938–981 | `StableMinimalModelMember`（及 5 个投影定理）、`XiStableModelMemberFor`、`XiStableMinimalModelMember`（及 `XiStableMinimalModelMember_eq_for`、单调性 `XiStableModelMemberFor_of_coeffSet_subset`、`..._of_nat_mul`）、`StableModuliData`（及 `.ofNumericalData`）、`StableFamilyData`、`SStableFamilyMem`、`S_Xi_Mem`；非空实例 `toy_stable_minimal_member`、`toy_xi_stable_minimal_member`、`toyStableFamilyXi`、`toy_S_Xi_Mem` | **部分覆盖（成员/结构条件完整接口化，模空间存在性未证）**。行 938–979 稳定极小模型、`Ξ`-稳定极小模型与 `𝔖_slc(Ξ)` 族成员条件（含精确 `Set.Ico 0 ε` 小非负有理 `t`）已形式化并有非空实例证明。行 980–981 引用外部文献 Birkar-Moduli Theorem 1.14 的“存在射影粗模空间 `M_slc(Ξ)`”属于外部文献定理，本轮未证明、未用 megatheorem，保持未覆盖。 |
| `prose:1000-1068` | 1000–1068 | `TargetNumericalData`、`div_int_iff_mem_coeffSet`、`TargetNumericalData.coeffSet_subset`、`S_XiPrime_ModuliData`、`S_XiPrime_Mem`（及 `S_XiPrime_Mem_iff`）、`SRuleTargetModuli`、`FunctorialDivisorRule`（含 `Nout`、由 `Dout = Ξ′.cp • Nout` 自动满足的 `D = c′N`、有效性、`S_{Ξ′}` 目标成员、`iso_invariant`、`baseChange` 等字段）及规则定理 `Dout_eq`、`target_mem`、`iso_invariant`、`baseChange`、`baseChange_twice`、`baseChange_comp`、`iso_trans`、`Dout_determined_by_Nout`；非空实例 `targetDataZeroOverOne`、`targetDataRatioSix`、`targetDataRule`、`toy_S_XiPrime_Mem`、`toyFunctorialDivisorRule`、`toyRule_applied_target_mem`、`toyRule_baseChange_at_toyFamily` | **结构/规则条件完整接口化（非空实例已证）；自然变换推论未包含在本块**。行 1012–1068 的目标数据约束、`S_{Ξ′}` 成员条件、输出除子 `D_R = c′ N_R ≥ 0`、条件 (1)(2)(3) 及派生复合/传递性质均已真实证明并有小模型见证。紧随其后的环境 `prop:1070`（`prop-rule-natural-transformation`，行 1070–1092）不在本 prose 块内，本轮**未证**、保持 `unmapped`。 |
| `prose:362-366`（补充关联块，非本任务四个主块之一） | 362–366 | `rJet`、`cJet`（及 `rJet_pos`、`cJet_nonneg`） | **部分覆盖（仅数值定义）**。行 364–365 的二项式系数 `r_{d,m} = C(d+m, d)` 与 `c_{d,m} = C(d+m, d+1)` 的 ℚ 数值已精确定义并证明正值/非负性。行 367–378 的射影丛秩 `h^0(X,A)`、`m`-jet 稳定性定义、`R_m(X,A)` 射影除子与线丛行列式解释未形式化，保持 `in_progress`/`unmapped`（由 paper-owner 决定）。 |
| `thm:380`（`thm-intro-jets`） | 380–421（聚焦 399–405，参数定义 362–366） | `rJet`、`cJet`（及 `rJet_pos`、`cJet_nonneg`）、`jetSigmaPolyAt`（及 `jetSigmaPolyAt_eq`）、`jet_denom_pos`、`jet_denom_ne_zero`、`jetSigmaPolyAt_c_zero`、`jetSigmaPolyAt_t_zero`、`jetSigmaPolyAt_targetPoly`、`jetSigmaPolyAt_targetPoly_eq_rpow_mul` | **部分覆盖（仅数值/多项式取值子部分）**。定义了行 399–405 的逐点取值函数 `jetSigmaPolyAt d σ r c t = (1 + c t)^d σ(r t/(1+c t))`，证明了 `c = 0`、`t = 0`、CY 型 `σ` 化简与 `t ≥ 0` 分母非零。**未证**：对一般 `deg σ ≤ d` 的 `σ` 证明 `σ′` 是多项式（`σ′ ∈ ℚ[t]` 整体恒等式）、射影 `m`-jet 稳定条件、除子 `R_m(X,A)` 的构造与有效性、`R_m ~ r_{d,m}A + c_{d,m}K_X`、局部闭/开子函子 (1) 与 jet 规则 (2) 的整体函子存在性、`Cl(X)[r_{d,m}]` 可重构性论断 (3) 与粗模空间拟有限/紧化论断 (4)。**绝不能标 `proved`**。 |
| `thm:4043`（`thm-jet-rules-moduli`） | 4043–4108（聚焦 4082–4085） | `gammaJetPrime`、`mem_gammaJetPrime`、`mem_gammaJetPrime_iff`、`gammaJetPrime_pos_of_mem`、`gammaJetPrime_all_pos`、`gammaJetPrime_mem_Ioi`、`targetDataWithJetGamma`、`targetDataWithJetGamma_gamma_iff`、`targetDataJetScaled`（及 `..._gamma_mem`）、`jetSigmaPolyAt` 系列 | **部分覆盖（仅 `Γ′` 有限集与 `σ′` 逐点公式子部分）**。完整证明了行 4082 的 `Γ′ = {r_{d,m}^e v \| v ∈ Γ, 0 ≤ e ≤ d}` 集合构造、成员充要刻画、元素正性以及 `TargetNumericalData` 的非空组装；行 4084–4085 的 `σ′` 以 `jetSigmaPolyAt` 精确定义并证明基本缩放性质。**未证**：`c′` 的具体选取及 `c/c′ ∈ ℤ_{≥0}` 构造、一般 `σ` 的 `σ′` 多项式性证明、定理整体 `𝔯_m` 函子规则存在性与其余各条 (1)–(5)（含粗模空间态射 `ρ_m` 等）。**绝不能标 `proved`**。 |
| `prop:4294`（`prop-cy-jet-moduli`） | 4294–4344（聚焦 4323–4325、4375、4381–4383） | `gammaCYPrime`、`mem_gammaCYPrime`、`gammaCYPrime_pos_of_mem`、`gammaCYPrime_all_pos`、`sigmaCYPrime`、`eval_sigmaCYPrime`、`sigmaCYPrime_targetPoly`、`targetDataOfCY`（及 `targetDataOfCY_gamma_iff`、`targetDataOfCY_sigma_eval`）、`targetPoly_C_scale`、`targetPoly_scale_eval`、`CY_rpow_mul_eval`、`jetSigmaPolyAt_targetPoly`、`jetSigmaPolyAt_targetPoly_eq_rpow_mul`、`jetSigmaPolyAt_jet_targetPoly`（及 `_of_nonneg`、`_eq_rpow_mul`）、`cy_jet_sigma_full_chain`、`targetDataCYScaled`（及 `targetDataCYScaled_sigma_eval`） | **部分覆盖（数值与多项式变换公式已完整证明，命题几何结论未证）**。在 `1 + c_{d,m}t ≠ 0` 下完整证明了 `σ′(t) = (1+c_{d,m}t)^d σ(r_{d,m}t/(1+c_{d,m}t)) = r_{d,m}^d σ(t)`（CY 情形）以及多项式恒等式 `sigmaCYPrime = r^d σ`，并完整证明 `Γ′ = {r_{d,m}^d v}` 的成员刻画与正性。**未证**：命题前提中的 CY/常收缩几何推导（Kawamata–Viehweg 消失、局部自由性等文献论证）、整体函子规则存在性、以及 `(2)` 拟有限性 `(quasi-finite)` 与 `(3)` 可重构性 / 单射性（行 4328–4342）。**绝不能标 `proved`**。 |

### schema 2.0.0 `units` 分区对应明细（合并 `origin/main` 后补充）

- 注意：任务下达时 `main` 为 schema v1（`prose_blocks` 含 `prose:735-780` 等 4 个 id）；当前 `origin/main` 已升级到 `schema_version: 2.0.0`（`paper-map.json` 改用 `units` 全正文不相交行分区，`prose_blocks` 字段已迁移为逐段 `prose_block:<行>` / `display_block:<行>` unit）。本 worker 严格遵守文件所有权，**未修改 `paper-map.json`、`inventory-summary.json`、`proof-manifest.json`、`README.md`、`docs/NEXT.md`、`docs/SourceMap.md`、`formalization.yaml`**。
- 依最新 `AGENTS.md` 与 `scripts/source_partition.py` `validate_units_policy`：`theorem_env` 只能取 `unmapped`/`in_progress`/`proved`；`content_kind = definition` 的单位可取 `formalized`（需映射到真实 `def`/`structure` 而非 axiom，并附 `lean_declarations` 与 `cloud_run_url`）；`status = proved` 仅允许 `theorem_env`/`equation` 且需非作者 `reviewer` 与 `review_note`。
- 下表按原任务四个 prose 范围列出所有相交的 schema-v2 unit id，供 paper-owner 合并时逐一核对：

| 原 v1 标签 / 范围 | schema-v2 相交 unit id（按 content_kind 分组） | 建议处理口径（由 paper-owner 审核决定） |
|---|---|---|
| `prose:735-780`（行 735–780） | equation（6 个）: `display_block:735[735-738]`、`display_block:740[740-742]`、`display_block:752[752-754]`、`display_block:757[757-760]`、`display_block:768[768-770]`、`display_block:775[775-778]`<br>definition（2 个）: `prose_block:739[739-739]`、`prose_block:743[743-751]`<br>prose_unreviewed（6 个）: `prose_block:755[755-756]`、`prose_block:761[761-765]`、`prose_block:766[766-767]`、`prose_block:771[771-772]`、`prose_block:773[773-774]`、`prose_block:779[779-781]` | 定义性内容对应 `NumericalData` / `GeometryTheory` / `ModelData` / `PolarisedMinimalMember` 等真实 `structure`/`def`（接口化外部几何）；建议整体先标 `in_progress`（混合了 equation 与 prose_unreviewed 单位）；对纯 `definition` 单位 paper-owner 审核接口定义充分后可按 schema-v2 规则改 `formalized`。 |
| `prose:785-838`（行 785–838） | definition（4 个）: `prose_block:785[785-785]`、`prose_block:789[789-804]`、`prose_block:805[805-807]`、`prose_block:818[818-818]`<br>equation（4 个）: `display_block:786[786-788]`、`display_block:808[808-812]`、`display_block:819[819-821]`、`display_block:832[832-836]`<br>prose_unreviewed（4 个）: `prose_block:813[813-817]`、`prose_block:822[822-830]`、`prose_block:831[831-831]`、`prose_block:837[837-839]` | 族与同构/子函子/lc/klt 定义对应 `FamilyData` / `FamilyMemberPred` / `PolarisedFamily` / `FamilyIsomorphism` / `FamilyIsoPreserving` / `Subfunctor` 等；含未覆盖的范畴论/sheafification 段落（行 841 起不在范围内，但行 806–816 范畴论与行 825–829 群胚未完整覆盖），建议标 `in_progress`（部分定义单位可经审核后单独处理）。 |
| `prose:938-981`（行 938–981） | definition（6 个）: `prose_block:934[934-947]`、`prose_block:948[948-948]`、`prose_block:952[952-960]`、`prose_block:961[961-961]`、`prose_block:965[965-977]`、`prose_block:978[978-986]`<br>equation（2 个）: `display_block:949[949-951]`、`display_block:962[962-964]` | `prose_block:934`、`prose_block:948`、`prose_block:952`、`prose_block:961`、`prose_block:965` 的成员与族定义已建立；`prose_block:978` 跨至行 986 含行 980–981 外部粗模空间存在性（未证）——`prose_block:978` 切勿标 `formalized`/`proved`，建议 `in_progress` 或仅保留部分 `lean_declarations` 并说明外部定理未覆盖。 |
| `prose:1000-1068`（行 1000–1068） | prose_unreviewed（12 个）: `prose_block:1000[1000-1001]`、`prose_block:1005[1005-1005]`、`prose_block:1009[1009-1011]`、`prose_block:1012[1012-1012]`、`prose_block:1017[1017-1017]`、`prose_block:1021[1021-1021]`、`prose_block:1026[1026-1026]`、`prose_block:1038[1038-1038]`、`prose_block:1042[1042-1044]`、`prose_block:1048[1048-1051]`、`prose_block:1057[1057-1064]`、`prose_block:1065[1065-1069]`<br>equation（9 个）: `display_block:1002[1002-1004]`、`display_block:1006[1006-1008]`、`display_block:1013[1013-1016]`、`display_block:1018[1018-1020]`、`display_block:1022[1022-1025]`、`display_block:1035[1035-1037]`、`display_block:1039[1039-1041]`、`display_block:1045[1045-1047]`、`display_block:1052[1052-1056]`<br>definition（2 个）: `display_block:1027[1027-1032]`、`prose_block:1033[1033-1034]` | `TargetNumericalData`、`S_XiPrime_Mem`、`FunctorialDivisorRule` 等已建立并有非空实例；`content_kind = equation` 单位（如行 1040 公式）若标 `proved` 需非作者 reviewer 审核；纯 `definition` 单位可由 paper-owner 审核后考虑 `formalized`，混合部分建议 `in_progress`。 |
| 补充 `prose:362-366`（行 362–366） | definition（2 个）: `prose_block:362[362-362]`、`display_block:363[363-366]` | `prose_block:362`（行 362 引导句 `Put`）与 `display_block:363`（行 363–366 `r_{d,m}`、`c_{d,m}` 公式）：`rJet`/`cJet` 已给 ℚ 数值定义；`display_block:363` 为 `content_kind=definition`（r/c 二项式系数公式本身已在 `rJet`/`cJet` 定义中精确给出，若 paper-owner 审核 `rJet`/`cJet` 为该公式精确形式可标 `formalized`，其余行 367+ 几何内容不在本块内）。 |

### 建议 paper-owner 的 `paper-map.json` 状态同步口径

- 本 worker 未修改 `paper-map.json`、`inventory-summary.json` 或 `proof-manifest.json`（按分工由 paper-owner 统一更新）。
- 对 prose 单位（v1 `prose:*` 标签 / schema-v2 `prose_block:*` 与 `display_block:*` 单位）：接口化定义与部分成员定理已存在，对应 `in_progress` 或经 paper-owner 审核后的定义单位 `formalized`（仅限 `content_kind=definition` 且映射到真实 `def`/`structure`、非公理），并填入下表相关 `lean_declarations` 与绿色云端 run URL；`thm:380`、`thm:4043`、`prop:4294` 均只完成了数值/多项式子部分，建议设为 `in_progress`（**不要设为 `proved`**），`lem:862`、`prop:1070` 保持 `unmapped`。

## 3. 新增 `structure` / `def` / `theorem` 完整全名清单（按文件分组）

### `TargetCoreData.lean`（模块 `Papers.arxiv_2612_25799.TargetCoreData`）

| 完整全名 | 种类 | 一句话说明 | 对应位置/块 |
|---|---|---|---|
| `Papers.arxiv_2612_25799.TargetCore.NumericalData` | `structure` | 源数值数据 Ξ = (d, Φ_c, Γ, σ)：d > 0、c ≥ 0、有限正有理数集 Γ、多项式 σ 且 natDegree σ ≤ d（行 734–738、771、948–950）。 | prose:735-780（Φ_c 与数值数据基础） |
| `Papers.arxiv_2612_25799.TargetCore.TargetNumericalData` | `structure` | 目标数值数据 Ξ′ = (d, Φ_{c′}, Γ′, σ′)：源 c ≥ 0、目标 cp = c′ > 0、c/cp ∈ ℤ_{≥0}、有限正有理数集 Gamma′ 与目标多项式 sigma′（行 1018–1024）。 | prose:1000-1068（以及 prose:735-780 的 Φ_c 基础） |
| `Papers.arxiv_2612_25799.TargetCore.targetPoly_natDegree_le` | `theorem` | 证明 deg(v·t^d) ≤ d（复用 Polynomial.natDegree_C_mul_X_pow_le，对应行 771）。 | prose:735-780（Φ_c 与数值数据基础） |
| `Papers.arxiv_2612_25799.TargetCore.targetPoly_natDegree_eq` | `theorem` | 证明 v ≠ 0 时 deg(v·t^d) = d。 | prose:735-780（Φ_c 与数值数据基础） |
| `Papers.arxiv_2612_25799.TargetCore.mem_coeffSet_self` | `theorem` | 证明 c ∈ Φ_c = coeffSet c（取 n = 1）。 | prose:735-780（Φ_c 与数值数据基础） |
| `Papers.arxiv_2612_25799.TargetCore.zero_le_of_mem_coeffSet` | `theorem` | 证明当 c ≥ 0 时，q ∈ coeffSet c 蕴含 q ≥ 0。 | prose:735-780（Φ_c 与数值数据基础） |
| `Papers.arxiv_2612_25799.TargetCore.coeffSet_add_mem` | `theorem` | Φ_c 对加法封闭（包装 Basic.add_mem_coeffSet）。 | prose:735-780（Φ_c 与数值数据基础） |
| `Papers.arxiv_2612_25799.TargetCore.coeffSet_subset_of_nat_mul` | `theorem` | 证明若 c = m·cp（m : ℕ），则 coeffSet c ⊆ coeffSet cp（见证数 k·m）。 | prose:1000-1068（以及 prose:735-780 的 Φ_c 基础） |
| `Papers.arxiv_2612_25799.TargetCore.div_int_iff_mem_coeffSet` | `theorem` | 核心充要条件：0 < cp 时，c/cp ∈ ℤ_{≥0} ↔ c ∈ coeffSet cp（双向显式证明，处理 Int/Nat cast）。 | prose:1000-1068（以及 prose:735-780 的 Φ_c 基础） |
| `Papers.arxiv_2612_25799.TargetCore.TargetNumericalData.coeffSet_subset` | `theorem` | 证明 TargetNumericalData 蕴含 Φ_c ⊆ Φ_{c′}（即 coeffSet c ⊆ coeffSet cp）。 | prose:1000-1068（以及 prose:735-780 的 Φ_c 基础） |
| `Papers.arxiv_2612_25799.TargetCore.nonempty_targetNumericalData_of_ratio` | `theorem` | 一般纯代数可满足性定理：给定 d>0、c≥0、cp>0、比值条件与正的 Γ 和任意 σ，可构造 Nonempty TargetNumericalData。 | prose:1000-1068（以及 prose:735-780 的 Φ_c 基础） |
| `Papers.arxiv_2612_25799.TargetCore.unitGamma` | `def` | 正有理数有限集实例 {1}。 | prose:735-780（Φ_c 与数值数据基础） |
| `Papers.arxiv_2612_25799.TargetCore.unitGamma_pos` | `theorem` | 证明 {1} 中元素全部严格为正。 | prose:735-780（Φ_c 与数值数据基础） |
| `Papers.arxiv_2612_25799.TargetCore.sourceDataTwo` | `def` | 非空源数据实例：d=1、c=2、Γ={1}、σ=targetPoly 1 1。 | prose:735-780（Φ_c 与数值数据基础） |
| `Papers.arxiv_2612_25799.TargetCore.sourceDataZeroC` | `def` | 非空源数据实例：d=1、c=0、Γ={1}、σ=targetPoly 1 1。 | prose:735-780（Φ_c 与数值数据基础） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataZeroOverOne` | `def` | 非空目标数据实例：c=0、c′=1（比值 0，复用 zero_source_over_target_int）。 | prose:1000-1068（以及 prose:735-780 的 Φ_c 基础） |
| `Papers.arxiv_2612_25799.TargetCore.ratio_three_halves_over_quarter` | `theorem` | 比值见证：(3/2)/(1/4) = 6 ∈ ℤ_{≥0}（norm_num 证明）。 | prose:1000-1068（以及 prose:735-780 的 Φ_c 基础） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataRatioSix` | `def` | 非空目标数据实例：c=3/2、c′=1/4（比值 6）。 | prose:1000-1068（以及 prose:735-780 的 Φ_c 基础） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataZeroOverOne_mem_iff` | `theorem` | 刻画 targetDataZeroOverOne.cp 对应的 coeffSet 成员（展开定义等价）。 | prose:735-780（Φ_c 与数值数据基础） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataRatioSix_coeffSet_subset` | `theorem` | 实例级验证 targetDataRatioSix 满足 coeffSet c ⊆ coeffSet cp。 | prose:1000-1068（以及 prose:735-780 的 Φ_c 基础） |

### `TargetCoreVolume.lean`（模块 `Papers.arxiv_2612_25799.TargetCoreVolume`）

| 完整全名 | 种类 | 一句话说明 | 对应位置/块 |
|---|---|---|---|
| `Papers.arxiv_2612_25799.TargetCore.targetPoly_C_scale` | `theorem` | 证明多项式缩放恒等式 C(r^d)·targetPoly d v = targetPoly d (r^d·v)。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.targetPoly_scale_eval` | `theorem` | 证明 targetPoly d (r^d·v) 在 t 处取值为 r^d·(v·t^d)。 | 行 776–777（CY σ 多项式基础）及 thm:380/prop:4294 的 σ 公式支撑 |
| `Papers.arxiv_2612_25799.TargetCore.CY_rpow_mul_eval` | `theorem` | 证明对 σ = targetPoly d v 有 r^d·σ(t) = (r^d·v)·t^d（行 4325、4383 右侧化简）。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.targetPoly_eval_pos` | `theorem` | 包装 eval_targetPoly_pos：0 < v 且 0 < t 时 targetPoly d v 取值为正。 | 行 776–777（CY σ 多项式基础）及 thm:380/prop:4294 的 σ 公式支撑 |
| `Papers.arxiv_2612_25799.TargetCore.gammaJetPrime` | `def` | 定义有限集 Γ′ = {r^e·v \| v ∈ Γ, 0 ≤ e ≤ d}（用 range (d+1) 的 biUnion 编码，行 4082）。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.mem_gammaJetPrime` | `theorem` | 证明 q ∈ gammaJetPrime r d Γ ↔ ∃ v ∈ Γ, ∃ e ∈ range (d+1), q = r^e·v。 | 行 776–777（CY σ 多项式基础）及 thm:380/prop:4294 的 σ 公式支撑 |
| `Papers.arxiv_2612_25799.TargetCore.mem_gammaJetPrime_iff` | `theorem` | 证明更干净的成员等价：∃ v ∈ Γ, ∃ e : ℕ, 0 ≤ e ∧ e ≤ d ∧ q = r^e·v。 | 行 776–777（CY σ 多项式基础）及 thm:380/prop:4294 的 σ 公式支撑 |
| `Papers.arxiv_2612_25799.TargetCore.gammaCYPrime` | `def` | 定义 CY 情形有限集 Γ′ = {r^d·v \| v ∈ Γ}（Finset.image，行 4323、4375）。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.mem_gammaCYPrime` | `theorem` | 证明 q ∈ gammaCYPrime r d Γ ↔ ∃ v ∈ Γ, q = r^d·v。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.gammaJetPrime_pos_of_mem` | `theorem` | 证明当 r > 0 且 Γ 元素为正时，gammaJetPrime 的成员严格为正。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.gammaJetPrime_all_pos` | `theorem` | 以 ∀ v ∈ ..., 0 < v 形式给出 gammaJetPrime 元素正性（直接匹配 TargetNumericalData 字段）。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.gammaJetPrime_mem_Ioi` | `theorem` | 证明 gammaJetPrime 的元素落在 Set.Ioi 0 中。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.gammaCYPrime_pos_of_mem` | `theorem` | 证明当 r > 0 且 Γ 元素为正时，gammaCYPrime 的成员严格为正。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.gammaCYPrime_all_pos` | `theorem` | 以字段形状给出 gammaCYPrime 的全部元素正性。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.sigmaCYPrime` | `def` | 定义多项式 σ′ = C(r^d)·σ（对应 σ′(t) = r^d·σ(t)）。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.eval_sigmaCYPrime` | `theorem` | 证明 sigmaCYPrime 求值公式：(sigmaCYPrime r d σ).eval t = r^d·σ.eval t（行 4325）。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.sigmaCYPrime_targetPoly` | `theorem` | 证明对 CY 源 σ = targetPoly d v，sigmaCYPrime r d σ = targetPoly d (r^d·v)。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.rJet` | `def` | 定义 jet 二项式系数 r_{d,m} = C(d+m, d) 的 ℚ 值（行 364）。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.cJet` | `def` | 定义 jet 二项式系数 c_{d,m} = C(d+m, d+1) 的 ℚ 值（行 365）。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.rJet_pos` | `theorem` | 证明 rJet d m > 0（由 Nat.choose_pos 与 cast 正性推出）。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.cJet_nonneg` | `theorem` | 证明 cJet d m ≥ 0。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.jet_denom_pos` | `theorem` | 证明当 t ≥ 0 时 1 + c_{d,m}·t > 0（故分母自动非零）。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.jet_denom_ne_zero` | `theorem` | 证明当 t ≥ 0 时 1 + c_{d,m}·t ≠ 0。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt` | `def` | 定义 jet 目标多项式逐点取值公式 (1 + c·t)^d · σ(r·t/(1 + c·t))，指数为显式维数 d（行 403–404、4084–4085）。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_eq` | `theorem` | jetSigmaPolyAt 的定义等式（rfl）。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_c_zero` | `theorem` | 证明当 c = 0 时 jet 公式化为 σ(r·t)。 | 行 776–777（CY σ 多项式基础）及 thm:380/prop:4294 的 σ 公式支撑 |
| `Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_t_zero` | `theorem` | 证明在 t = 0 时 jet 公式化为 σ(0)。 | 行 776–777（CY σ 多项式基础）及 thm:380/prop:4294 的 σ 公式支撑 |
| `Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_targetPoly` | `theorem` | 核心 CY 定理：当 1 + c·t ≠ 0 时，(1 + c·t)^d·(v·(rt/(1+ct))^d) = (r^d·v)·t^d（显式 div_pow/mul_pow 与 field_simp/ring 证明）。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_targetPoly_eq_rpow_mul` | `theorem` | CY 情形下 (1 + c·t)^d·σ(r·t/(1+c·t)) = r^d·σ(t) 的左至右形式（行 4381–4383）。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly` | `theorem` | 代入 r_{d,m}、c_{d,m} 后，在分母非零下证明 CY jet 公式等于 (r_{d,m}^d·v)·t^d。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly_of_nonneg` | `theorem` | 代入 r_{d,m}、c_{d,m} 后，对 t ≥ 0 自动证明分母正非零并给出 CY 公式。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly_eq_rpow_mul` | `theorem` | 代入 r_{d,m}、c_{d,m} 后证明 CY 情形 σ′(t) = r_{d,m}^d·σ(t)（行 4381–4383）。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.cy_jet_sigma_full_chain` | `theorem` | 给出完整等式链 σ′(t) = (1+c t)^d σ(rt/(1+ct)) = r^d·σ(t) = r^d·v·t^d。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataOfCY` | `def` | 由 CY 数据构造 TargetNumericalData，其 Γ′ = gammaCYPrime r d Γ、σ′ = sigmaCYPrime r d σ，正性由已证定理保证。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataOfCY_gamma_iff` | `theorem` | 证明 targetDataOfCY 的 Γ′ 成员刻画（行 4323）。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataOfCY_sigma_eval` | `theorem` | 证明 targetDataOfCY 的 σ′ 逐点等于 r^d·σ(t)（行 4325）。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataWithJetGamma` | `def` | 构造使用一般 jet Γ′ = {r_{d,m}^e v \| 0 ≤ e ≤ d} 的 TargetNumericalData（行 4082，指定任意目标多项式 σ′）。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataWithJetGamma_gamma_iff` | `theorem` | 证明 targetDataWithJetGamma 的 Γ′ 成员区间指数刻画。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.ratio_two_over_one` | `theorem` | 比值见证：sourceDataTwo.c / 1 = 2 ∈ ℤ_{≥0}。 | 行 776–777（CY σ 多项式基础）及 thm:380/prop:4294 的 σ 公式支撑 |
| `Papers.arxiv_2612_25799.TargetCore.targetDataCYScaled` | `def` | 具体非空 CY 缩放目标数据实例（r = 2、c′ = 1）。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataCYScaled_sigma_eval` | `theorem` | 实例级验证 targetDataCYScaled 的 σ′(t) = 2^1·σ(t)。 | prop:4294（行 4323–4325、4375、4381–4383 数值/多项式子部分，部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataJetScaled` | `def` | 具体非空 jet-Γ′ 目标数据实例（m = 1，使用 rJet/cJet 缩放集合）。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataJetScaled_gamma_mem` | `theorem` | 实例级给出其 Γ′ 的完整区间成员等价刻画。 | thm:4043（行 4082–4085）与 thm:380（行 399–405、362–366）数值/多项式子部分（部分覆盖） |

### `TargetCoreModels.lean`（模块 `Papers.arxiv_2612_25799.TargetCoreModels`）

| 完整全名 | 种类 | 一句话说明 | 对应位置/块 |
|---|---|---|---|
| `Papers.arxiv_2612_25799.TargetCore.GeometryTheory` | `structure` | 外部几何理论接口结构（14 个真实 Prop 谓词字段 + lc_of_klt 逻辑蕴含字段），表达 slc、收缩、Mumford 类/除子、相对 Mumford、局部稳定、Q-Cartier、lc/klt、有效性、除子拉回等外部概念，绝非 True 字段。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.ModelData` | `structure` | 候选模型纯数据结构（carrier、维数、KX、B、D、系数集、收缩目标、A、一般纤维指标与体积、纤维维数、体积多项式、全局体积）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember` | `def` | 𝓕_slc(d, Φ_c, Γ, σ) 成员谓词定义（行 745–760 六条件显式合取）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.ZeroDimFibreConvention` | `def` | 零维一般纤维约定 vol(A\|_F) = 1（行 779–780）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalModel` | `structure` | 打包 ModelData、六条件成员证明与零维纤维约定的极化最小模型结构。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.proj_slc_dim` | `theorem` | 提取极化最小模型成员条件 (i)：(X, B) 射影连通 slc 且 dim X = d。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.coeff_mem` | `theorem` | 提取条件 (ii)：B 的系数集 Bcoeffs 含于 coeffSet Ξ.c（Φ_c）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.semiample` | `theorem` | 提取条件 (iii)：KX + B 半 ample 并给出到 Ztarget 的收缩。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.ample_over` | `theorem` | 提取条件 (iv)：A 是 Q-Cartier 整 Mumford 类且在 Z 上 ample。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.fibre_vol_mem` | `theorem` | 提取条件 (v)：一般纤维体积 volF i 属于有限集 Γ。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.vol_poly_eventually_eq` | `theorem` | 提取条件 (vi)：存在 ε > 0 使 0 < t < ε 时 volPoly(t) = σ(t)。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalModel.vol_eq_one_of_fibreDim_zero` | `theorem` | 用零维纤维约定证明 fibreDim = 0 的一般纤维满足 volF = 1。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.cy_sigma_eq_poly_of_small_t` | `theorem` | 证明若多项式 σ 在区间 (0, ε)（ε > 0，无穷集）上等于 v·t^d，则 σ 作为多项式等于 targetPoly d v（用 Polynomial.eq_of_infinite_eval_eq 与 Set.Ioo_infinite）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.cy_sigma_natDegree` | `theorem` | 由小区间等于 v·t^d 推出 deg σ = d（行 767–771）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.cy_sigma_eval_pos` | `theorem` | 由小区间等于 v·t^d 与 v > 0 推出该小区间内 σ(t) > 0。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.sigma_eq_targetPoly_of_CY` | `theorem` | 行 773–777：当 K_X+B = 0 且体积多项式为 targetPoly d volGlobal 时，证明 σ = targetPoly d volGlobal。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.sigma_eval_eventually_of_CY` | `theorem` | 行 777 逐点形式：存在 ε > 0 使得 0 < t < ε 时 σ(t) = vol(A)·t^d。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.volGlobal_eq_of_volPoly_eq` | `theorem` | 由两个 targetPoly 多项式相等在 t=1 求值推出 volGlobal = v（全局体积等式）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.cy_vol_mem_Gamma_and_sigma` | `theorem` | 综合 CY 体积推论：vol(A) = v、vol(A) ∈ Γ、σ = targetPoly d v、0 < v（来自 Γ 正性）、deg σ = d 及对 t > 0 全局正值性。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.FamilyData` | `structure` | 极化最小模型族 (X, B), A → S 的纯数据结构（含几何点集与纤维模型数据映射）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.FamilyMemberPred` | `def` | 族成员谓词（行 785–800）：局部稳定、B = c • M（M 为相对 Mumford 除子）、A ∈ MCl、K_{X/S}+B 全局 Q-Cartier、几何纤维属 𝓕_slc、边界除子拉回。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.FamilyMemberPred.boundary_eq_smul` | `theorem` | 提取族成员条件中的边界等式 fam.B = Ξ.c • fam.M（行 792）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.FamilyMemberPred.fibres_mem` | `theorem` | 提取族成员条件中的几何纤维极化最小模型成员性质（行 795–797）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.PolarisedFamily` | `structure` | 打包 FamilyData 与 FamilyMemberPred 证书的极化最小模型族结构（行 785–800）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.PolarisedFamily.boundary_eq_base_smul` | `theorem` | 从打包的 PolarisedFamily 结构提取边界标量等式 pf.family.B = Ξ.c • pf.family.M。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.FamilyIsomorphism` | `structure` | 族同构数据（边界拉回函数 pullB 与类拉回函数 pullA）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.FamilyIsoPreserving` | `def` | 族同构保持 B 和 A 的谓词：e.pullB B′ = B 且 e.pullA A′ = A（行 805）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.FamilyIsomorphism.id` | `def` | 恒等同构（pullB、pullA 均为恒等函数）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.FamilyIsomorphism.comp` | `def` | 同构拉回映射的复合（先 e₂ 后 e₁）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.familyIsoPreserving_id` | `theorem` | 证明恒等拉回映射保持任意 B 与 A（行 805，⟨rfl, rfl⟩）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.familyIsoPreserving_comp` | `theorem` | 证明若两个同构分别保持对应边界的拉回（fam₃→fam₂→fam₁），则复合拉回把 B₃、A₃ 映回 B₁、A₁。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.Subfunctor` | `structure` | 子函子结构（行 818–824）：mem 谓词、mem_le 包含于环境函子、pullback 运算与 pullback_closed 拉回封闭字段。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.Subfunctor.pullback_mem` | `theorem` | 用子函子字段证明：若 F ∈ 𝔉(S)，则沿基态射 g 的拉回仍在子函子中（行 822–823）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.Subfunctor.iter_pullback_mem` | `theorem` | 证明子函子成员沿两次连续基变换拉回 g₁(g₂(F)) 仍封闭（迭代复合封闭性）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.subfunctorInter` | `def` | 定义两个共享拉回运算的子函子之交，并证明 mem_le 与 pullback_closed 仍成立。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.subfunctorInter_mem_iff` | `theorem` | 交子函子的成员等价（Iff.rfl）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.LCFamilyMem` | `def` | lc 子函子的族成员谓词（在 FamilyMemberPred 内且所有几何纤维 lc，行 831–837）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.KltFamilyMem` | `def` | klt 子函子的族成员谓词（在 FamilyMemberPred 内且所有几何纤维 klt，行 831–837）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.KltFamilyMem.toLC` | `theorem` | 证明 klt 族成员谓词蕴含 lc 族成员谓词（用 G.lc_of_klt 逐几何纤维推出，行 831–837 的自然关系）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.subfunctorLC` | `def` | 构造 lc 子函子 Subfunctor 值（给定环境族与 lc 纤维在拉回下封闭的假设，证明全部字段）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.subfunctorKlt` | `def` | 构造 klt 子函子 Subfunctor 值（同理证明全部字段）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.subfunctorLC_mem_iff` | `theorem` | subfunctorLC 的成员等价刻画（Iff.rfl）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.subfunctorKlt_mem_iff` | `theorem` | subfunctorKlt 的成员等价刻画（Iff.rfl）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyProjSLC` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyProjSLC）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toySLCPair` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toySLCPair）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toySemiample` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toySemiample）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyQCIntMum` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyQCIntMum）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyMCl` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyMCl）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyAmpleOver` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyAmpleOver）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyDivAmpleOver` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyDivAmpleOver）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyRelMumDiv` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyRelMumDiv）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyLocStable` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyLocStable）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyGlobQCart` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyGlobQCart）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyLC` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyLC）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyKlt` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyKlt）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyEffDiv` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyEffDiv）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyDivPull` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyDivPull）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toy_lc_of_klt` | `theorem` | 在小模型中证明 klt (-1 < x ∧ 0 < b) 蕴含 lc (-1 ≤ x ∧ 0 ≤ b)（le_of_lt）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyGeometryTheory` | `def` | 具体非平凡小模型几何理论实例（载体 ℚ，谓词为区间/非负不等式、自然数整数表示 ∃ n, q = n、严格正性、边界拉回等式 b′ = b，非恒真）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyLC_not_everywhere_true` | `theorem` | 非退化见证：toyLC 在系数 -1 处不成立（证明该谓词确实非恒真）。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyKlt_not_everywhere_true` | `theorem` | 非退化见证：toyKlt 在系数 0 处不成立。 | prose:735-780 / prose:785-838 / prose:938-981 共用的小模型谓词接口实例 |
| `Papers.arxiv_2612_25799.TargetCore.toyBcoeffs` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyBcoeffs）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyDcoeffs` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyDcoeffs）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyFibres` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyFibres）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyVolF` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyVolF）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyFibreDim` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyFibreDim）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyGeomPts` | `def` | 具体有理数小模型实例或在该小模型上真实证明的引理（toyGeomPts）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyModelData` | `def` | 具体极化模型数据实例：carrier = 1/2、dim = 1、B = 2、Bcoeffs = {2} ⊂ Φ_2、volF = 1、volPoly = targetPoly 1 1。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyModelData_member` | `theorem` | 完整证明 toyModelData 满足 PolarisedMinimalMember 全部六条件（含 Set ℚ/Finset ℚ 显式成员证明与 norm_num）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyModelData_zero_dim_conv` | `theorem` | 证明 toyModelData 满足零维纤维约定（fibreDim 恒 0 且 volF 恒 1，非空泛验证）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyModelData_zero_dim_fibre_exists` | `theorem` | 显式给出零维且体积为 1 的一般纤维指标见证 i = 0。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyPolarisedMinimalModel` | `def` | 打包好的具体 PolarisedMinimalModel 结构值。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyModelCY` | `def` | 满足 K_X + B = 0 的具体 Calabi–Yau 型模型数据（KX = -2，B = 2）。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyModelCY_hCY` | `theorem` | 证明 toyModelCY 满足 KX + B = 0。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyModelCY_member` | `theorem` | 证明 toyModelCY 属于 𝓕_slc(sourceDataTwo)。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toy_CY_volume_conclusions` | `theorem` | 在 K_X + B = 0 且 v = 1 ∈ Γ 下实例级验证 vol(A) = 1 ∈ Γ、σ = targetPoly 1 1 与正值性。 | prose:735-780（含行 766–780 CY 体积与零维纤维约定） |
| `Papers.arxiv_2612_25799.TargetCore.toyFamilyData` | `def` | 具体极化族数据实例（base = 0、B = 2、M = 1、A = 1、常值纤维 toyModelData）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyFamilyMember` | `theorem` | 证明 toyFamilyData 满足 FamilyMemberPred 全部六项（含 2 = 2 • 1 的 Module ℚ ℚ 等式）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyPolarisedFamily` | `def` | 具体 PolarisedFamily 结构值实例（包含 toyFamilyMember 证明）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyPolarisedFamily_boundary` | `theorem` | 实例级验证 toyPolarisedFamily 满足边界等式 B = c • M。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyFamilyIsomorphism` | `def` | 具体族同构数据实例（恒等拉回）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyFamilyIsoPreserving` | `theorem` | 证明恒等同构保持 toyFamilyData 的 B 与 A。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyLCSubfunctor` | `def` | 具体 lc 子函子实例（恒等基变换拉回的 Subfunctor 结构值）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyKltSubfunctor` | `def` | 具体 klt 子函子实例。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyKltFamilyMem` | `theorem` | 证明 toyFamilyData 满足 klt 族成员谓词。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyLCFamilyMem` | `theorem` | 由 klt 成员谓词经已证 KltFamilyMem.toLC 推出 lc 成员谓词。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyKltSubfunctor_mem` | `theorem` | 验证 toyFamilyData 属于具体 klt 子函子。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyLCSubfunctor_mem` | `theorem` | 验证 toyFamilyData 属于具体 lc 子函子。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyKltSubfunctor_mem_le_ambient` | `theorem` | 用 Subfunctor.mem_le 验证 klt 子函子成员属于环境族谓词（体现 𝔉(S) ⊆ 𝔉_slc(S)）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyInterSubfunctor` | `def` | 具体子函子交实例（lc 与 klt 子函子的交，仍满足拉回封闭）。 | prose:785-838 |
| `Papers.arxiv_2612_25799.TargetCore.toyInterSubfunctor_mem` | `theorem` | 验证交子函子在 toyFamilyData 上非空（成员成立）。 | prose:785-838 |

### `TargetCoreRules.lean`（模块 `Papers.arxiv_2612_25799.TargetCoreRules`）

| 完整全名 | 种类 | 一句话说明 | 对应位置/块 |
|---|---|---|---|
| `Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember` | `def` | 稳定极小模型 (X, B), D 成员谓词（行 938–946 五条：射影连通 slc、D 系数非负、K_X+B 半ample收缩、D over Z ample、0 < t ≪ 1 时 slc）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember.proj_slc` | `theorem` | 提取稳定极小模型条件 1：(X, B) 为射影连通 slc 对（行 940）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember.effective_coeffs` | `theorem` | 提取稳定极小模型条件 2：D 的系数非负（D ≥ 0，行 941）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember.semiample` | `theorem` | 提取稳定极小模型条件 3：KX + B 半 ample 给出收缩（行 942）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember.ample_over` | `theorem` | 提取稳定极小模型条件 4：D 在收缩目标 Z 上 ample（行 943）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember.slc_small_t` | `theorem` | 提取稳定极小模型条件 5：0 < t ≪ 1 时 (X, B + t•D) 为 slc（行 945）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.XiStableModelMemberFor` | `def` | 带参数 (d, cPhi, Γ, σ) 的 Ξ-稳定极小模型成员条件（行 952–959，支持 Φ_c 与 Φ_{c′} 复用）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.XiStableMinimalModelMember` | `def` | Ξ = (d, Φ_c, Γ, σ)-稳定极小模型成员谓词（应用于 Ξ 的分量）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.XiStableMinimalModelMember_eq_for` | `theorem` | XiStableMinimalModelMember 展开为四参数形式（Iff.rfl）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.XiStableModelMemberFor_of_coeffSet_subset` | `theorem` | 证明当 coeffSet c1 ⊆ coeffSet c2 时，(d, c1, Γ, σ)-稳定极小模型成员自动成为 (d, c2, Γ, σ) 成员（仅系数集单调）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.XiStableModelMemberFor_of_nat_mul` | `theorem` | 证明当 c1 = k·cp（k : ℕ）时 XiStableModelMemberFor 可由 c1 传递到 cp。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.StableModuliData` | `structure` | 𝔖_slc(d, Φ_{cPhi}, Γ, σ) 参数及 B = cB • M、D = cD • N 系数参数打包。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.StableModuliData.ofNumericalData` | `def` | 由源 Ξ 构造 𝔖_slc(Ξ) 的参数（cB = cD = cPhi = Ξ.c）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.S_XiPrime_ModuliData` | `def` | 由目标 Ξ′ 构造 S_{Ξ′} := 𝔖_slc(d, Φ_{c′}, Γ′, σ′) 的参数（行 1026–1030）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.StableFamilyData` | `structure` | 稳定极小模型族 (X, B), D → S 的纯数据结构（B、D、M、N、几何点与纤维数据）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.SStableFamilyMem` | `def` | 稳定族成员条件（行 966–975）：B = cB • M、D = cD • N、M,N 相对 Mumford、B,D 有效、∃ ε > 0 对 t ∈ Set.Ico 0 ε 局部稳定、几何纤维全为对应 Ξ-稳定极小模型。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.S_Xi_Mem` | `def` | 𝔖_slc(Ξ) 的成员谓词（行 978）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.S_XiPrime_Mem` | `def` | S_{Ξ′} := 𝔖_slc(d, Φ_{c′}, Γ′, σ′) 的成员谓词（行 1026–1030 要求的精确命名定义）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.S_XiPrime_Mem_iff` | `theorem` | S_XiPrime_Mem 的展开等价引理（Iff.rfl）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.SRuleTargetModuli` | `def` | 函子除子规则的目标稳定族参数（保留源 B = Ξ.c • M，D = c′ • N，纤维为 Φ_{c′}, Γ′, σ′，行 1040、1065）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule` | `structure` | 函子除子规则结构（行 1000–1068）：Nout、Dout 定义所需拉回/映射函数，hd 维数一致，及 N Mumford、D 有效、目标 S_{Ξ′} 成员、同构不变、基变换相容等真实方程/谓词字段。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Dout` | `def` | 定义规则输出除子 D_R := Ξ′.cp • Nout（使 D = c′·N 自动成立，行 1040）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Dout_eq` | `theorem` | 证明 R.Dout fam = Ξ′.cp • R.Nout fam（行 1040 的 D = c′·N 定义等式，rfl）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Dout_effective` | `theorem` | 由规则字段推出输出除子 D_R 在 inF fam 下有效（≥ 0）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Nout_mumford` | `theorem` | 由规则字段推出 N_R 在 inF fam 下是相对 Mumford 除子（行 1044）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.target_mem` | `theorem` | 以 Dout 形式陈述条件 (1)：输出稳定族属于目标模条件（行 1045–1048）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.iso_invariant` | `theorem` | 以 Dout 形式陈述条件 (2)：同构不变性 R.Dout fam′ = isoDivMap e (R.Dout fam)（行 1049–1050）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.baseChange` | `theorem` | 以 Dout 形式陈述条件 (3)：基变换相容方程（行 1051–1057）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.baseChange_twice` | `theorem` | 由 hInF_pull 与两次基变换方程链式推出连续两次拉回后的相容公式。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.baseChange_comp` | `theorem` | 给定族拉回的复合函子律时，证明沿复合基态射 comp g h 拉回的 Dout 公式。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.iso_trans` | `theorem` | 证明沿两个复合同构的 Dout 不变性传递公式（同构链式相容）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Dout_determined_by_Nout` | `theorem` | 证明若两规则的 Nout 逐族相等，则其输出除子 Dout 也相等（D 由 N 唯一决定）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toy_stable_minimal_member` | `theorem` | 证明 toyModelData 满足 StableMinimalModelMember 全部五条件。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.toy_xi_stable_minimal_member` | `theorem` | 证明 toyModelData 是 sourceDataTwo-稳定极小模型。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.coeffSet_two_subset_one` | `theorem` | 证明 coeffSet 2 ⊆ coeffSet 1（因 2 = 2·1）。 | prose:938-981 与 S_{Ξ′} 的桥接引理 |
| `Papers.arxiv_2612_25799.TargetCore.toy_xi_stable_for_one` | `theorem` | 证明 toyModelData 满足参数 (1, Φ_1, {1}, targetPoly 1 1) 的 XiStableModelMemberFor（由 Φ_2 ⊆ Φ_1 推出）。 | prose:938-981 与 S_{Ξ′} 的桥接引理 |
| `Papers.arxiv_2612_25799.TargetCore.ratio_two_div_one` | `theorem` | 比值见证 2/1 = 2 ∈ ℤ_{≥0}。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.targetDataRule` | `def` | 具体目标数据实例 Ξ′₀：d=1、源 c=2、目标 cp=1（比值 2）、Γ′={1}、σ′=targetPoly 1 1。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyStableFamilyXi` | `def` | 𝔖_slc(sourceDataTwo) 的具体族数据实例。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.toy_S_Xi_Mem` | `theorem` | 证明 toyStableFamilyXi 满足 S_Xi_Mem（含 Set.Ico 0 1 上的局部稳定与非负性证明）。 | prose:938-981（行 938–979 成员/族谓词部分；行 980–981 外部粗模空间文献定理未证） |
| `Papers.arxiv_2612_25799.TargetCore.toyStableFamilyXiPrime` | `def` | S_{Ξ′₀} 的具体族数据实例（B = M = 2，D = N = 2）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toy_S_XiPrime_Mem` | `theorem` | 完整证明 toyStableFamilyXiPrime 满足 S_XiPrime_Mem（非空参数实例见证）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyRuleInF` | `def` | 具体源子函子谓词：属 FamilyMemberPred 且几何纤维为 toyModelData 的族集合。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyMkStable` | `def` | 把极化族 (fam, dval) 组装为目标稳定族数据（保留 fam 的 X、B、M、几何点与纤维，仅替换极化为 D = dval）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyMkStable_target_mem` | `theorem` | 在源子函子成员条件下证明组装后的目标族满足 SRuleTargetModuli 的 SStableFamilyMem（含 t ∈ Ico 0 1 局部稳定与纤维证明）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyRuleNout` | `def` | 具体输出 Mumford 除子函数 Nout := 1。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyRuleIsoRel` | `def` | 具体族同构关系：fam′ = fam 且 e = 1。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyRuleIsoDivMap` | `def` | 具体同构除子映射 D ↦ e·D。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyFunctorialDivisorRule` | `def` | 具体非空 FunctorialDivisorRule 结构值，全部字段用 norm_num/rfl/已证引理真实证明。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyFamilyData_in_toyRuleInF` | `theorem` | 证明 toyFamilyData 属于具体源子函子 toyRuleInF（故子函子在实例上非空）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyRule_Dout_value` | `theorem` | 证明具体规则的输出除子 Dout 恒等于 1（c′·N = 1·1 = 1）。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyRule_applied_target_mem` | `theorem` | 实例级调用已证 target_mem 性质，展示具体规则在 toyFamilyData 上产出目标成员。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |
| `Papers.arxiv_2612_25799.TargetCore.toyRule_baseChange_at_toyFamily` | `theorem` | 实例级展示基变换相容方程在 toyFamilyData 上成立。 | prose:1000-1068（S_{Ξ′} 与函子除子规则；thm:4043/prop:4294 数值部分由 TargetCoreVolume 覆盖） |

## 4. paper-owner 自动读取专用 JSON 映射与诚实审计（schema v2）

> 本节专为 paper-owner 的自动解析脚本编写：下方三个 `json` 代码块均为严格合法的独立 JSON 对象（顶层 `"block_type"` 分别为 `"TargetCore.declarations_by_file"`、`"TargetCore.theorem_env_schema_v2_mapping"`、`"TargetCore.prose_definition_mappings"`），可用正则提取 fenced block 后 `json.loads` 直接读取。全部数组内的完整全名均已由 Python 对照四个 `.lean` 源码中的声明类型逐一校验（`lean_declarations`/`small_model_witness_theorems`/`proved_support_theorems` 数组中只放 `theorem` 全名；`lean_structures_and_defs`/`small_model_instance_defs` 数组中只放 `structure`/`def` 全名）。本文件不含 `abbrev`/`lemma` 关键字声明（所有引理均以 `theorem` 声明）。

### 4.1 全部新增声明清单（`kind` 标明 `structure`/`def`/`theorem`，`desc` 为一句话说明）
共 207 个顶层声明（`TargetCoreData.lean` 20 个、`TargetCoreVolume.lean` 43 个、`TargetCoreModels.lean` 91 个、`TargetCoreRules.lean` 53 个）。所有名称位于命名空间 `Papers.arxiv_2612_25799.TargetCore` 下（下面 `name` 字段已写完整全名）。

```json
{
  "block_type": "TargetCore.declarations_by_file",
  "namespace_prefix": "Papers.arxiv_2612_25799.TargetCore",
  "counts": {
    "TargetCoreData.lean": 20,
    "TargetCoreVolume.lean": 43,
    "TargetCoreModels.lean": 91,
    "TargetCoreRules.lean": 53
  },
  "total": 207,
  "files": {
    "TargetCoreData.lean": [
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.NumericalData",
        "kind": "structure",
        "desc": "源数值数据 Ξ = (d, Φ_c, Γ, σ)：d > 0、c ≥ 0、有限正有理数集 Γ、多项式 σ 且 natDegree σ ≤ d（行 734–738、771、948–950）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.TargetNumericalData",
        "kind": "structure",
        "desc": "目标数值数据 Ξ′ = (d, Φ_{c′}, Γ′, σ′)：源 c ≥ 0、目标 cp = c′ > 0、c/cp ∈ ℤ_{≥0}、有限正有理数集 Gamma′ 与目标多项式 sigma′（行 1018–1024）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetPoly_natDegree_le",
        "kind": "theorem",
        "desc": "证明 deg(v·t^d) ≤ d（复用 Polynomial.natDegree_C_mul_X_pow_le，对应行 771）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetPoly_natDegree_eq",
        "kind": "theorem",
        "desc": "证明 v ≠ 0 时 deg(v·t^d) = d。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.mem_coeffSet_self",
        "kind": "theorem",
        "desc": "证明 c ∈ Φ_c = coeffSet c（取 n = 1）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.zero_le_of_mem_coeffSet",
        "kind": "theorem",
        "desc": "证明当 c ≥ 0 时，q ∈ coeffSet c 蕴含 q ≥ 0。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.coeffSet_add_mem",
        "kind": "theorem",
        "desc": "Φ_c 对加法封闭（包装 Basic.add_mem_coeffSet）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.coeffSet_subset_of_nat_mul",
        "kind": "theorem",
        "desc": "证明若 c = m·cp（m : ℕ），则 coeffSet c ⊆ coeffSet cp（见证数 k·m）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.div_int_iff_mem_coeffSet",
        "kind": "theorem",
        "desc": "核心充要条件：0 < cp 时，c/cp ∈ ℤ_{≥0} ↔ c ∈ coeffSet cp（双向显式证明，处理 Int/Nat cast）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.TargetNumericalData.coeffSet_subset",
        "kind": "theorem",
        "desc": "证明 TargetNumericalData 蕴含 Φ_c ⊆ Φ_{c′}（即 coeffSet c ⊆ coeffSet cp）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.nonempty_targetNumericalData_of_ratio",
        "kind": "theorem",
        "desc": "一般纯代数可满足性定理：给定 d>0、c≥0、cp>0、比值条件与正的 Γ 和任意 σ，可构造 Nonempty TargetNumericalData。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.unitGamma",
        "kind": "def",
        "desc": "正有理数有限集实例 {1}。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.unitGamma_pos",
        "kind": "theorem",
        "desc": "证明 {1} 中元素全部严格为正。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.sourceDataTwo",
        "kind": "def",
        "desc": "非空源数据实例：d=1、c=2、Γ={1}、σ=targetPoly 1 1。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.sourceDataZeroC",
        "kind": "def",
        "desc": "非空源数据实例：d=1、c=0、Γ={1}、σ=targetPoly 1 1。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataZeroOverOne",
        "kind": "def",
        "desc": "非空目标数据实例：c=0、c′=1（比值 0，复用 zero_source_over_target_int）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.ratio_three_halves_over_quarter",
        "kind": "theorem",
        "desc": "比值见证：(3/2)/(1/4) = 6 ∈ ℤ_{≥0}（norm_num 证明）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataRatioSix",
        "kind": "def",
        "desc": "非空目标数据实例：c=3/2、c′=1/4（比值 6）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataZeroOverOne_mem_iff",
        "kind": "theorem",
        "desc": "刻画 targetDataZeroOverOne.cp 对应的 coeffSet 成员（展开定义等价）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataRatioSix_coeffSet_subset",
        "kind": "theorem",
        "desc": "实例级验证 targetDataRatioSix 满足 coeffSet c ⊆ coeffSet cp。"
      }
    ],
    "TargetCoreVolume.lean": [
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetPoly_C_scale",
        "kind": "theorem",
        "desc": "证明多项式缩放恒等式 C(r^d)·targetPoly d v = targetPoly d (r^d·v)。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetPoly_scale_eval",
        "kind": "theorem",
        "desc": "证明 targetPoly d (r^d·v) 在 t 处取值为 r^d·(v·t^d)。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.CY_rpow_mul_eval",
        "kind": "theorem",
        "desc": "证明对 σ = targetPoly d v 有 r^d·σ(t) = (r^d·v)·t^d（行 4325、4383 右侧化简）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetPoly_eval_pos",
        "kind": "theorem",
        "desc": "包装 eval_targetPoly_pos：0 < v 且 0 < t 时 targetPoly d v 取值为正。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.gammaJetPrime",
        "kind": "def",
        "desc": "定义有限集 Γ′ = {r^e·v | v ∈ Γ, 0 ≤ e ≤ d}（用 range (d+1) 的 biUnion 编码，行 4082）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.mem_gammaJetPrime",
        "kind": "theorem",
        "desc": "证明 q ∈ gammaJetPrime r d Γ ↔ ∃ v ∈ Γ, ∃ e ∈ range (d+1), q = r^e·v。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.mem_gammaJetPrime_iff",
        "kind": "theorem",
        "desc": "证明更干净的成员等价：∃ v ∈ Γ, ∃ e : ℕ, 0 ≤ e ∧ e ≤ d ∧ q = r^e·v。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.gammaCYPrime",
        "kind": "def",
        "desc": "定义 CY 情形有限集 Γ′ = {r^d·v | v ∈ Γ}（Finset.image，行 4323、4375）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.mem_gammaCYPrime",
        "kind": "theorem",
        "desc": "证明 q ∈ gammaCYPrime r d Γ ↔ ∃ v ∈ Γ, q = r^d·v。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.gammaJetPrime_pos_of_mem",
        "kind": "theorem",
        "desc": "证明当 r > 0 且 Γ 元素为正时，gammaJetPrime 的成员严格为正。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.gammaJetPrime_all_pos",
        "kind": "theorem",
        "desc": "以 ∀ v ∈ ..., 0 < v 形式给出 gammaJetPrime 元素正性（直接匹配 TargetNumericalData 字段）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.gammaJetPrime_mem_Ioi",
        "kind": "theorem",
        "desc": "证明 gammaJetPrime 的元素落在 Set.Ioi 0 中。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.gammaCYPrime_pos_of_mem",
        "kind": "theorem",
        "desc": "证明当 r > 0 且 Γ 元素为正时，gammaCYPrime 的成员严格为正。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.gammaCYPrime_all_pos",
        "kind": "theorem",
        "desc": "以字段形状给出 gammaCYPrime 的全部元素正性。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.sigmaCYPrime",
        "kind": "def",
        "desc": "定义多项式 σ′ = C(r^d)·σ（对应 σ′(t) = r^d·σ(t)）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.eval_sigmaCYPrime",
        "kind": "theorem",
        "desc": "证明 sigmaCYPrime 求值公式：(sigmaCYPrime r d σ).eval t = r^d·σ.eval t（行 4325）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.sigmaCYPrime_targetPoly",
        "kind": "theorem",
        "desc": "证明对 CY 源 σ = targetPoly d v，sigmaCYPrime r d σ = targetPoly d (r^d·v)。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.rJet",
        "kind": "def",
        "desc": "定义 jet 二项式系数 r_{d,m} = C(d+m, d) 的 ℚ 值（行 364）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.cJet",
        "kind": "def",
        "desc": "定义 jet 二项式系数 c_{d,m} = C(d+m, d+1) 的 ℚ 值（行 365）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.rJet_pos",
        "kind": "theorem",
        "desc": "证明 rJet d m > 0（由 Nat.choose_pos 与 cast 正性推出）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.cJet_nonneg",
        "kind": "theorem",
        "desc": "证明 cJet d m ≥ 0。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.jet_denom_pos",
        "kind": "theorem",
        "desc": "证明当 t ≥ 0 时 1 + c_{d,m}·t > 0（故分母自动非零）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.jet_denom_ne_zero",
        "kind": "theorem",
        "desc": "证明当 t ≥ 0 时 1 + c_{d,m}·t ≠ 0。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt",
        "kind": "def",
        "desc": "定义 jet 目标多项式逐点取值公式 (1 + c·t)^d · σ(r·t/(1 + c·t))，指数为显式维数 d（行 403–404、4084–4085）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_eq",
        "kind": "theorem",
        "desc": "jetSigmaPolyAt 的定义等式（rfl）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_c_zero",
        "kind": "theorem",
        "desc": "证明当 c = 0 时 jet 公式化为 σ(r·t)。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_t_zero",
        "kind": "theorem",
        "desc": "证明在 t = 0 时 jet 公式化为 σ(0)。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_targetPoly",
        "kind": "theorem",
        "desc": "核心 CY 定理：当 1 + c·t ≠ 0 时，(1 + c·t)^d·(v·(rt/(1+ct))^d) = (r^d·v)·t^d（显式 div_pow/mul_pow 与 field_simp/ring 证明）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_targetPoly_eq_rpow_mul",
        "kind": "theorem",
        "desc": "CY 情形下 (1 + c·t)^d·σ(r·t/(1+c·t)) = r^d·σ(t) 的左至右形式（行 4381–4383）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly",
        "kind": "theorem",
        "desc": "代入 r_{d,m}、c_{d,m} 后，在分母非零下证明 CY jet 公式等于 (r_{d,m}^d·v)·t^d。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly_of_nonneg",
        "kind": "theorem",
        "desc": "代入 r_{d,m}、c_{d,m} 后，对 t ≥ 0 自动证明分母正非零并给出 CY 公式。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly_eq_rpow_mul",
        "kind": "theorem",
        "desc": "代入 r_{d,m}、c_{d,m} 后证明 CY 情形 σ′(t) = r_{d,m}^d·σ(t)（行 4381–4383）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.cy_jet_sigma_full_chain",
        "kind": "theorem",
        "desc": "给出完整等式链 σ′(t) = (1+c t)^d σ(rt/(1+ct)) = r^d·σ(t) = r^d·v·t^d。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataOfCY",
        "kind": "def",
        "desc": "由 CY 数据构造 TargetNumericalData，其 Γ′ = gammaCYPrime r d Γ、σ′ = sigmaCYPrime r d σ，正性由已证定理保证。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataOfCY_gamma_iff",
        "kind": "theorem",
        "desc": "证明 targetDataOfCY 的 Γ′ 成员刻画（行 4323）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataOfCY_sigma_eval",
        "kind": "theorem",
        "desc": "证明 targetDataOfCY 的 σ′ 逐点等于 r^d·σ(t)（行 4325）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataWithJetGamma",
        "kind": "def",
        "desc": "构造使用一般 jet Γ′ = {r_{d,m}^e v | 0 ≤ e ≤ d} 的 TargetNumericalData（行 4082，指定任意目标多项式 σ′）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataWithJetGamma_gamma_iff",
        "kind": "theorem",
        "desc": "证明 targetDataWithJetGamma 的 Γ′ 成员区间指数刻画。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.ratio_two_over_one",
        "kind": "theorem",
        "desc": "比值见证：sourceDataTwo.c / 1 = 2 ∈ ℤ_{≥0}。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataCYScaled",
        "kind": "def",
        "desc": "具体非空 CY 缩放目标数据实例（r = 2、c′ = 1）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataCYScaled_sigma_eval",
        "kind": "theorem",
        "desc": "实例级验证 targetDataCYScaled 的 σ′(t) = 2^1·σ(t)。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataJetScaled",
        "kind": "def",
        "desc": "具体非空 jet-Γ′ 目标数据实例（m = 1，使用 rJet/cJet 缩放集合）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataJetScaled_gamma_mem",
        "kind": "theorem",
        "desc": "实例级给出其 Γ′ 的完整区间成员等价刻画。"
      }
    ],
    "TargetCoreModels.lean": [
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.GeometryTheory",
        "kind": "structure",
        "desc": "外部几何理论接口结构（14 个真实 Prop 谓词字段 + lc_of_klt 逻辑蕴含字段），表达 slc、收缩、Mumford 类/除子、相对 Mumford、局部稳定、Q-Cartier、lc/klt、有效性、除子拉回等外部概念，绝非 True 字段。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.ModelData",
        "kind": "structure",
        "desc": "候选模型纯数据结构（carrier、维数、KX、B、D、系数集、收缩目标、A、一般纤维指标与体积、纤维维数、体积多项式、全局体积）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember",
        "kind": "def",
        "desc": "𝓕_slc(d, Φ_c, Γ, σ) 成员谓词定义（行 745–760 六条件显式合取）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.ZeroDimFibreConvention",
        "kind": "def",
        "desc": "零维一般纤维约定 vol(A|_F) = 1（行 779–780）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalModel",
        "kind": "structure",
        "desc": "打包 ModelData、六条件成员证明与零维纤维约定的极化最小模型结构。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.proj_slc_dim",
        "kind": "theorem",
        "desc": "提取极化最小模型成员条件 (i)：(X, B) 射影连通 slc 且 dim X = d。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.coeff_mem",
        "kind": "theorem",
        "desc": "提取条件 (ii)：B 的系数集 Bcoeffs 含于 coeffSet Ξ.c（Φ_c）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.semiample",
        "kind": "theorem",
        "desc": "提取条件 (iii)：KX + B 半 ample 并给出到 Ztarget 的收缩。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.ample_over",
        "kind": "theorem",
        "desc": "提取条件 (iv)：A 是 Q-Cartier 整 Mumford 类且在 Z 上 ample。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.fibre_vol_mem",
        "kind": "theorem",
        "desc": "提取条件 (v)：一般纤维体积 volF i 属于有限集 Γ。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember.vol_poly_eventually_eq",
        "kind": "theorem",
        "desc": "提取条件 (vi)：存在 ε > 0 使 0 < t < ε 时 volPoly(t) = σ(t)。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalModel.vol_eq_one_of_fibreDim_zero",
        "kind": "theorem",
        "desc": "用零维纤维约定证明 fibreDim = 0 的一般纤维满足 volF = 1。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.cy_sigma_eq_poly_of_small_t",
        "kind": "theorem",
        "desc": "证明若多项式 σ 在区间 (0, ε)（ε > 0，无穷集）上等于 v·t^d，则 σ 作为多项式等于 targetPoly d v（用 Polynomial.eq_of_infinite_eval_eq 与 Set.Ioo_infinite）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.cy_sigma_natDegree",
        "kind": "theorem",
        "desc": "由小区间等于 v·t^d 推出 deg σ = d（行 767–771）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.cy_sigma_eval_pos",
        "kind": "theorem",
        "desc": "由小区间等于 v·t^d 与 v > 0 推出该小区间内 σ(t) > 0。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.sigma_eq_targetPoly_of_CY",
        "kind": "theorem",
        "desc": "行 773–777：当 K_X+B = 0 且体积多项式为 targetPoly d volGlobal 时，证明 σ = targetPoly d volGlobal。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.sigma_eval_eventually_of_CY",
        "kind": "theorem",
        "desc": "行 777 逐点形式：存在 ε > 0 使得 0 < t < ε 时 σ(t) = vol(A)·t^d。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.volGlobal_eq_of_volPoly_eq",
        "kind": "theorem",
        "desc": "由两个 targetPoly 多项式相等在 t=1 求值推出 volGlobal = v（全局体积等式）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.cy_vol_mem_Gamma_and_sigma",
        "kind": "theorem",
        "desc": "综合 CY 体积推论：vol(A) = v、vol(A) ∈ Γ、σ = targetPoly d v、0 < v（来自 Γ 正性）、deg σ = d 及对 t > 0 全局正值性。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FamilyData",
        "kind": "structure",
        "desc": "极化最小模型族 (X, B), A → S 的纯数据结构（含几何点集与纤维模型数据映射）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FamilyMemberPred",
        "kind": "def",
        "desc": "族成员谓词（行 785–800）：局部稳定、B = c • M（M 为相对 Mumford 除子）、A ∈ MCl、K_{X/S}+B 全局 Q-Cartier、几何纤维属 𝓕_slc、边界除子拉回。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FamilyMemberPred.boundary_eq_smul",
        "kind": "theorem",
        "desc": "提取族成员条件中的边界等式 fam.B = Ξ.c • fam.M（行 792）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FamilyMemberPred.fibres_mem",
        "kind": "theorem",
        "desc": "提取族成员条件中的几何纤维极化最小模型成员性质（行 795–797）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.PolarisedFamily",
        "kind": "structure",
        "desc": "打包 FamilyData 与 FamilyMemberPred 证书的极化最小模型族结构（行 785–800）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.PolarisedFamily.boundary_eq_base_smul",
        "kind": "theorem",
        "desc": "从打包的 PolarisedFamily 结构提取边界标量等式 pf.family.B = Ξ.c • pf.family.M。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FamilyIsomorphism",
        "kind": "structure",
        "desc": "族同构数据（边界拉回函数 pullB 与类拉回函数 pullA）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FamilyIsoPreserving",
        "kind": "def",
        "desc": "族同构保持 B 和 A 的谓词：e.pullB B′ = B 且 e.pullA A′ = A（行 805）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FamilyIsomorphism.id",
        "kind": "def",
        "desc": "恒等同构（pullB、pullA 均为恒等函数）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FamilyIsomorphism.comp",
        "kind": "def",
        "desc": "同构拉回映射的复合（先 e₂ 后 e₁）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.familyIsoPreserving_id",
        "kind": "theorem",
        "desc": "证明恒等拉回映射保持任意 B 与 A（行 805，⟨rfl, rfl⟩）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.familyIsoPreserving_comp",
        "kind": "theorem",
        "desc": "证明若两个同构分别保持对应边界的拉回（fam₃→fam₂→fam₁），则复合拉回把 B₃、A₃ 映回 B₁、A₁。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.Subfunctor",
        "kind": "structure",
        "desc": "子函子结构（行 818–824）：mem 谓词、mem_le 包含于环境函子、pullback 运算与 pullback_closed 拉回封闭字段。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.Subfunctor.pullback_mem",
        "kind": "theorem",
        "desc": "用子函子字段证明：若 F ∈ 𝔉(S)，则沿基态射 g 的拉回仍在子函子中（行 822–823）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.Subfunctor.iter_pullback_mem",
        "kind": "theorem",
        "desc": "证明子函子成员沿两次连续基变换拉回 g₁(g₂(F)) 仍封闭（迭代复合封闭性）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.subfunctorInter",
        "kind": "def",
        "desc": "定义两个共享拉回运算的子函子之交，并证明 mem_le 与 pullback_closed 仍成立。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.subfunctorInter_mem_iff",
        "kind": "theorem",
        "desc": "交子函子的成员等价（Iff.rfl）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.LCFamilyMem",
        "kind": "def",
        "desc": "lc 子函子的族成员谓词（在 FamilyMemberPred 内且所有几何纤维 lc，行 831–837）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.KltFamilyMem",
        "kind": "def",
        "desc": "klt 子函子的族成员谓词（在 FamilyMemberPred 内且所有几何纤维 klt，行 831–837）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.KltFamilyMem.toLC",
        "kind": "theorem",
        "desc": "证明 klt 族成员谓词蕴含 lc 族成员谓词（用 G.lc_of_klt 逐几何纤维推出，行 831–837 的自然关系）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.subfunctorLC",
        "kind": "def",
        "desc": "构造 lc 子函子 Subfunctor 值（给定环境族与 lc 纤维在拉回下封闭的假设，证明全部字段）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.subfunctorKlt",
        "kind": "def",
        "desc": "构造 klt 子函子 Subfunctor 值（同理证明全部字段）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.subfunctorLC_mem_iff",
        "kind": "theorem",
        "desc": "subfunctorLC 的成员等价刻画（Iff.rfl）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.subfunctorKlt_mem_iff",
        "kind": "theorem",
        "desc": "subfunctorKlt 的成员等价刻画（Iff.rfl）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyProjSLC",
        "kind": "def",
        "desc": "小模型谓词：射影连通 slc 对（0 ≤ x ≤ 1、0 ≤ b、0 < d）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toySLCPair",
        "kind": "def",
        "desc": "小模型谓词：slc 对（0 ≤ x ≤ 1 且 0 ≤ b）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toySemiample",
        "kind": "def",
        "desc": "小模型谓词：K_X+B 半 ample 收缩（0 ≤ div 且 0 ≤ z）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyQCIntMum",
        "kind": "def",
        "desc": "小模型谓词：非负 Q-Cartier 整 Mumford 类（0 ≤ a 且 ∃ n : ℕ, a = n）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyMCl",
        "kind": "def",
        "desc": "小模型谓词：MCl 非负性（0 ≤ a）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyAmpleOver",
        "kind": "def",
        "desc": "小模型谓词：A over Z ample（0 < a 且 0 ≤ z）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyDivAmpleOver",
        "kind": "def",
        "desc": "小模型谓词：D over Z ample（0 < div 且 0 ≤ z）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyRelMumDiv",
        "kind": "def",
        "desc": "小模型谓词：相对 Mumford 除子（∃ n : ℕ, div = n）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyLocStable",
        "kind": "def",
        "desc": "小模型谓词：局部稳定条件（0 ≤ x ≤ 1 且 0 ≤ b）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyGlobQCart",
        "kind": "def",
        "desc": "小模型谓词：全局 Q-Cartier 条件（0 ≤ x 且 0 ≤ b）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyLC",
        "kind": "def",
        "desc": "小模型 lc 谓词（-1 ≤ x 且 0 ≤ b）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyKlt",
        "kind": "def",
        "desc": "小模型 klt 谓词（-1 < x 且 0 < b）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyEffDiv",
        "kind": "def",
        "desc": "小模型有效除子谓词（0 ≤ div）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyDivPull",
        "kind": "def",
        "desc": "小模型除子拉回谓词（b′ = b 等式）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toy_lc_of_klt",
        "kind": "theorem",
        "desc": "在小模型中证明 klt (-1 < x ∧ 0 < b) 蕴含 lc (-1 ≤ x ∧ 0 ≤ b)（le_of_lt）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyGeometryTheory",
        "kind": "def",
        "desc": "具体非平凡小模型几何理论实例（载体 ℚ，谓词为区间/非负不等式、自然数整数表示 ∃ n, q = n、严格正性、边界拉回等式 b′ = b，非恒真）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyLC_not_everywhere_true",
        "kind": "theorem",
        "desc": "非退化见证：toyLC 在系数 -1 处不成立（证明该谓词确实非恒真）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyKlt_not_everywhere_true",
        "kind": "theorem",
        "desc": "非退化见证：toyKlt 在系数 0 处不成立。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyBcoeffs",
        "kind": "def",
        "desc": "小模型 B 系数集 {2}（包含于 Φ_2）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyDcoeffs",
        "kind": "def",
        "desc": "小模型 D 系数集 {2}。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyFibres",
        "kind": "def",
        "desc": "小模型一般纤维有限指标集 {0}。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyVolF",
        "kind": "def",
        "desc": "小模型纤维体积常值函数（恒为 1）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyFibreDim",
        "kind": "def",
        "desc": "小模型纤维维数常值函数（恒为 0，非空泛验证零维约定）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyGeomPts",
        "kind": "def",
        "desc": "小模型几何点集合 {0}。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyModelData",
        "kind": "def",
        "desc": "具体极化模型数据实例：carrier = 1/2、dim = 1、B = 2、Bcoeffs = {2} ⊂ Φ_2、volF = 1、volPoly = targetPoly 1 1。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyModelData_member",
        "kind": "theorem",
        "desc": "完整证明 toyModelData 满足 PolarisedMinimalMember 全部六条件（含 Set ℚ/Finset ℚ 显式成员证明与 norm_num）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyModelData_zero_dim_conv",
        "kind": "theorem",
        "desc": "证明 toyModelData 满足零维纤维约定（fibreDim 恒 0 且 volF 恒 1，非空泛验证）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyModelData_zero_dim_fibre_exists",
        "kind": "theorem",
        "desc": "显式给出零维且体积为 1 的一般纤维指标见证 i = 0。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyPolarisedMinimalModel",
        "kind": "def",
        "desc": "打包好的具体 PolarisedMinimalModel 结构值。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyModelCY",
        "kind": "def",
        "desc": "满足 K_X + B = 0 的具体 Calabi–Yau 型模型数据（KX = -2，B = 2）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyModelCY_hCY",
        "kind": "theorem",
        "desc": "证明 toyModelCY 满足 KX + B = 0。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyModelCY_member",
        "kind": "theorem",
        "desc": "证明 toyModelCY 属于 𝓕_slc(sourceDataTwo)。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toy_CY_volume_conclusions",
        "kind": "theorem",
        "desc": "在 K_X + B = 0 且 v = 1 ∈ Γ 下实例级验证 vol(A) = 1 ∈ Γ、σ = targetPoly 1 1 与正值性。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyFamilyData",
        "kind": "def",
        "desc": "具体极化族数据实例（base = 0、B = 2、M = 1、A = 1、常值纤维 toyModelData）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyFamilyMember",
        "kind": "theorem",
        "desc": "证明 toyFamilyData 满足 FamilyMemberPred 全部六项（含 2 = 2 • 1 的 Module ℚ ℚ 等式）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyPolarisedFamily",
        "kind": "def",
        "desc": "具体 PolarisedFamily 结构值实例（包含 toyFamilyMember 证明）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyPolarisedFamily_boundary",
        "kind": "theorem",
        "desc": "实例级验证 toyPolarisedFamily 满足边界等式 B = c • M。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyFamilyIsomorphism",
        "kind": "def",
        "desc": "具体族同构数据实例（恒等拉回）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyFamilyIsoPreserving",
        "kind": "theorem",
        "desc": "证明恒等同构保持 toyFamilyData 的 B 与 A。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyLCSubfunctor",
        "kind": "def",
        "desc": "具体 lc 子函子实例（恒等基变换拉回的 Subfunctor 结构值）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyKltSubfunctor",
        "kind": "def",
        "desc": "具体 klt 子函子实例。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyKltFamilyMem",
        "kind": "theorem",
        "desc": "证明 toyFamilyData 满足 klt 族成员谓词。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyLCFamilyMem",
        "kind": "theorem",
        "desc": "由 klt 成员谓词经已证 KltFamilyMem.toLC 推出 lc 成员谓词。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyKltSubfunctor_mem",
        "kind": "theorem",
        "desc": "验证 toyFamilyData 属于具体 klt 子函子。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyLCSubfunctor_mem",
        "kind": "theorem",
        "desc": "验证 toyFamilyData 属于具体 lc 子函子。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyKltSubfunctor_mem_le_ambient",
        "kind": "theorem",
        "desc": "用 Subfunctor.mem_le 验证 klt 子函子成员属于环境族谓词（体现 𝔉(S) ⊆ 𝔉_slc(S)）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyInterSubfunctor",
        "kind": "def",
        "desc": "具体子函子交实例（lc 与 klt 子函子的交，仍满足拉回封闭）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyInterSubfunctor_mem",
        "kind": "theorem",
        "desc": "验证交子函子在 toyFamilyData 上非空（成员成立）。"
      }
    ],
    "TargetCoreRules.lean": [
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember",
        "kind": "def",
        "desc": "稳定极小模型 (X, B), D 成员谓词（行 938–946 五条：射影连通 slc、D 系数非负、K_X+B 半ample收缩、D over Z ample、0 < t ≪ 1 时 slc）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember.proj_slc",
        "kind": "theorem",
        "desc": "提取稳定极小模型条件 1：(X, B) 为射影连通 slc 对（行 940）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember.effective_coeffs",
        "kind": "theorem",
        "desc": "提取稳定极小模型条件 2：D 的系数非负（D ≥ 0，行 941）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember.semiample",
        "kind": "theorem",
        "desc": "提取稳定极小模型条件 3：KX + B 半 ample 给出收缩（行 942）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember.ample_over",
        "kind": "theorem",
        "desc": "提取稳定极小模型条件 4：D 在收缩目标 Z 上 ample（行 943）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember.slc_small_t",
        "kind": "theorem",
        "desc": "提取稳定极小模型条件 5：0 < t ≪ 1 时 (X, B + t•D) 为 slc（行 945）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.XiStableModelMemberFor",
        "kind": "def",
        "desc": "带参数 (d, cPhi, Γ, σ) 的 Ξ-稳定极小模型成员条件（行 952–959，支持 Φ_c 与 Φ_{c′} 复用）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.XiStableMinimalModelMember",
        "kind": "def",
        "desc": "Ξ = (d, Φ_c, Γ, σ)-稳定极小模型成员谓词（应用于 Ξ 的分量）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.XiStableMinimalModelMember_eq_for",
        "kind": "theorem",
        "desc": "XiStableMinimalModelMember 展开为四参数形式（Iff.rfl）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.XiStableModelMemberFor_of_coeffSet_subset",
        "kind": "theorem",
        "desc": "证明当 coeffSet c1 ⊆ coeffSet c2 时，(d, c1, Γ, σ)-稳定极小模型成员自动成为 (d, c2, Γ, σ) 成员（仅系数集单调）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.XiStableModelMemberFor_of_nat_mul",
        "kind": "theorem",
        "desc": "证明当 c1 = k·cp（k : ℕ）时 XiStableModelMemberFor 可由 c1 传递到 cp。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.StableModuliData",
        "kind": "structure",
        "desc": "𝔖_slc(d, Φ_{cPhi}, Γ, σ) 参数及 B = cB • M、D = cD • N 系数参数打包。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.StableModuliData.ofNumericalData",
        "kind": "def",
        "desc": "由源 Ξ 构造 𝔖_slc(Ξ) 的参数（cB = cD = cPhi = Ξ.c）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.S_XiPrime_ModuliData",
        "kind": "def",
        "desc": "由目标 Ξ′ 构造 S_{Ξ′} := 𝔖_slc(d, Φ_{c′}, Γ′, σ′) 的参数（行 1026–1030）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.StableFamilyData",
        "kind": "structure",
        "desc": "稳定极小模型族 (X, B), D → S 的纯数据结构（B、D、M、N、几何点与纤维数据）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.SStableFamilyMem",
        "kind": "def",
        "desc": "稳定族成员条件（行 966–975）：B = cB • M、D = cD • N、M,N 相对 Mumford、B,D 有效、∃ ε > 0 对 t ∈ Set.Ico 0 ε 局部稳定、几何纤维全为对应 Ξ-稳定极小模型。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.S_Xi_Mem",
        "kind": "def",
        "desc": "𝔖_slc(Ξ) 的成员谓词（行 978）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.S_XiPrime_Mem",
        "kind": "def",
        "desc": "S_{Ξ′} := 𝔖_slc(d, Φ_{c′}, Γ′, σ′) 的成员谓词（行 1026–1030 要求的精确命名定义）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.S_XiPrime_Mem_iff",
        "kind": "theorem",
        "desc": "S_XiPrime_Mem 的展开等价引理（Iff.rfl）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.SRuleTargetModuli",
        "kind": "def",
        "desc": "函子除子规则的目标稳定族参数（保留源 B = Ξ.c • M，D = c′ • N，纤维为 Φ_{c′}, Γ′, σ′，行 1040、1065）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule",
        "kind": "structure",
        "desc": "函子除子规则结构（行 1000–1068）：Nout、Dout 定义所需拉回/映射函数，hd 维数一致，及 N Mumford、D 有效、目标 S_{Ξ′} 成员、同构不变、基变换相容等真实方程/谓词字段。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Dout",
        "kind": "def",
        "desc": "定义规则输出除子 D_R := Ξ′.cp • Nout（使 D = c′·N 自动成立，行 1040）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Dout_eq",
        "kind": "theorem",
        "desc": "证明 R.Dout fam = Ξ′.cp • R.Nout fam（行 1040 的 D = c′·N 定义等式，rfl）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Dout_effective",
        "kind": "theorem",
        "desc": "由规则字段推出输出除子 D_R 在 inF fam 下有效（≥ 0）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Nout_mumford",
        "kind": "theorem",
        "desc": "由规则字段推出 N_R 在 inF fam 下是相对 Mumford 除子（行 1044）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.target_mem",
        "kind": "theorem",
        "desc": "以 Dout 形式陈述条件 (1)：输出稳定族属于目标模条件（行 1045–1048）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.iso_invariant",
        "kind": "theorem",
        "desc": "以 Dout 形式陈述条件 (2)：同构不变性 R.Dout fam′ = isoDivMap e (R.Dout fam)（行 1049–1050）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.baseChange",
        "kind": "theorem",
        "desc": "以 Dout 形式陈述条件 (3)：基变换相容方程（行 1051–1057）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.baseChange_twice",
        "kind": "theorem",
        "desc": "由 hInF_pull 与两次基变换方程链式推出连续两次拉回后的相容公式。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.baseChange_comp",
        "kind": "theorem",
        "desc": "给定族拉回的复合函子律时，证明沿复合基态射 comp g h 拉回的 Dout 公式。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.iso_trans",
        "kind": "theorem",
        "desc": "证明沿两个复合同构的 Dout 不变性传递公式（同构链式相容）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Dout_determined_by_Nout",
        "kind": "theorem",
        "desc": "证明若两规则的 Nout 逐族相等，则其输出除子 Dout 也相等（D 由 N 唯一决定）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toy_stable_minimal_member",
        "kind": "theorem",
        "desc": "证明 toyModelData 满足 StableMinimalModelMember 全部五条件。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toy_xi_stable_minimal_member",
        "kind": "theorem",
        "desc": "证明 toyModelData 是 sourceDataTwo-稳定极小模型。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.coeffSet_two_subset_one",
        "kind": "theorem",
        "desc": "证明 coeffSet 2 ⊆ coeffSet 1（因 2 = 2·1）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toy_xi_stable_for_one",
        "kind": "theorem",
        "desc": "证明 toyModelData 满足参数 (1, Φ_1, {1}, targetPoly 1 1) 的 XiStableModelMemberFor（由 Φ_2 ⊆ Φ_1 推出）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.ratio_two_div_one",
        "kind": "theorem",
        "desc": "比值见证 2/1 = 2 ∈ ℤ_{≥0}。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.targetDataRule",
        "kind": "def",
        "desc": "具体目标数据实例 Ξ′₀：d=1、源 c=2、目标 cp=1（比值 2）、Γ′={1}、σ′=targetPoly 1 1。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyStableFamilyXi",
        "kind": "def",
        "desc": "𝔖_slc(sourceDataTwo) 的具体族数据实例。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toy_S_Xi_Mem",
        "kind": "theorem",
        "desc": "证明 toyStableFamilyXi 满足 S_Xi_Mem（含 Set.Ico 0 1 上的局部稳定与非负性证明）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyStableFamilyXiPrime",
        "kind": "def",
        "desc": "S_{Ξ′₀} 的具体族数据实例（B = M = 2，D = N = 2）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toy_S_XiPrime_Mem",
        "kind": "theorem",
        "desc": "完整证明 toyStableFamilyXiPrime 满足 S_XiPrime_Mem（非空参数实例见证）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyRuleInF",
        "kind": "def",
        "desc": "具体源子函子谓词：属 FamilyMemberPred 且几何纤维为 toyModelData 的族集合。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyMkStable",
        "kind": "def",
        "desc": "把极化族 (fam, dval) 组装为目标稳定族数据（保留 fam 的 X、B、M、几何点与纤维，仅替换极化为 D = dval）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyMkStable_target_mem",
        "kind": "theorem",
        "desc": "在源子函子成员条件下证明组装后的目标族满足 SRuleTargetModuli 的 SStableFamilyMem（含 t ∈ Ico 0 1 局部稳定与纤维证明）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyRuleNout",
        "kind": "def",
        "desc": "具体输出 Mumford 除子函数 Nout := 1。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyRuleIsoRel",
        "kind": "def",
        "desc": "具体族同构关系：fam′ = fam 且 e = 1。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyRuleIsoDivMap",
        "kind": "def",
        "desc": "具体同构除子映射 D ↦ e·D。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyFunctorialDivisorRule",
        "kind": "def",
        "desc": "具体非空 FunctorialDivisorRule 结构值，全部字段用 norm_num/rfl/已证引理真实证明。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyFamilyData_in_toyRuleInF",
        "kind": "theorem",
        "desc": "证明 toyFamilyData 属于具体源子函子 toyRuleInF（故子函子在实例上非空）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyRule_Dout_value",
        "kind": "theorem",
        "desc": "证明具体规则的输出除子 Dout 恒等于 1（c′·N = 1·1 = 1）。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyRule_applied_target_mem",
        "kind": "theorem",
        "desc": "实例级调用已证 target_mem 性质，展示具体规则在 toyFamilyData 上产出目标成员。"
      },
      {
        "name": "Papers.arxiv_2612_25799.TargetCore.toyRule_baseChange_at_toyFamily",
        "kind": "theorem",
        "desc": "实例级展示基变换相容方程在 toyFamilyData 上成立。"
      }
    ]
  }
}
```

### 4.2 对应 `theorem_env`（61 个定理类环境）的 schema-v2 映射建议（JSON）
`thm:380`、`thm:4043`、`prop:4294` 均只完成数值/多项式公式子部分，**建议 `suggested_status = "in_progress"`，绝不建议 `proved`**；`lem:862`、`prop:1070` 未覆盖，建议保持 `unmapped`（空数组）。`start_line`/`end_line` 取自合并后 `paper-map.json` 的精确 `unit` 边界。

```json
{
  "block_type": "TargetCore.theorem_env_schema_v2_mapping",
  "schema_version": "2.0.0",
  "warning": "Never mark proved for partial coverage. lean_declarations arrays contain only proved theorem full names; related_structures_and_defs lists supporting structure/def names separately. unmapped entries keep empty arrays.",
  "theorem_env_items": [
    {
      "unit_id": "thm:380",
      "label": "thm-intro-jets",
      "start_line": 380,
      "end_line": 421,
      "suggested_status": "in_progress",
      "lean_declarations": [
        "Papers.arxiv_2612_25799.TargetCore.rJet_pos",
        "Papers.arxiv_2612_25799.TargetCore.cJet_nonneg",
        "Papers.arxiv_2612_25799.TargetCore.jet_denom_pos",
        "Papers.arxiv_2612_25799.TargetCore.jet_denom_ne_zero",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_eq",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_c_zero",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_t_zero",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_targetPoly",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_targetPoly_eq_rpow_mul",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly_of_nonneg",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly_eq_rpow_mul",
        "Papers.arxiv_2612_25799.TargetCore.cy_jet_sigma_full_chain"
      ],
      "related_structures_and_defs": [
        "Papers.arxiv_2612_25799.TargetCore.rJet",
        "Papers.arxiv_2612_25799.TargetCore.cJet",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt"
      ],
      "note": "Only numeric/polynomial pointwise formula subpart (lines 399–405 with r_{d,m}, c_{d,m} from 362–366). sigma_prime polynomiality for general deg sigma <= d, m-jet stability, R_m construction/effectivity and R_m ~ rA+cK_X, items (1)-(4) unproved. Keep in_progress, never proved."
    },
    {
      "unit_id": "thm:4043",
      "label": "thm-jet-rules-moduli",
      "start_line": 4043,
      "end_line": 4108,
      "suggested_status": "in_progress",
      "lean_declarations": [
        "Papers.arxiv_2612_25799.TargetCore.mem_gammaJetPrime",
        "Papers.arxiv_2612_25799.TargetCore.mem_gammaJetPrime_iff",
        "Papers.arxiv_2612_25799.TargetCore.gammaJetPrime_pos_of_mem",
        "Papers.arxiv_2612_25799.TargetCore.gammaJetPrime_all_pos",
        "Papers.arxiv_2612_25799.TargetCore.gammaJetPrime_mem_Ioi",
        "Papers.arxiv_2612_25799.TargetCore.targetDataWithJetGamma_gamma_iff",
        "Papers.arxiv_2612_25799.TargetCore.targetDataJetScaled_gamma_mem",
        "Papers.arxiv_2612_25799.TargetCore.jet_denom_pos",
        "Papers.arxiv_2612_25799.TargetCore.jet_denom_ne_zero",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_eq",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_c_zero",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_t_zero",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_targetPoly",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly_of_nonneg"
      ],
      "related_structures_and_defs": [
        "Papers.arxiv_2612_25799.TargetCore.gammaJetPrime",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt",
        "Papers.arxiv_2612_25799.TargetCore.targetDataWithJetGamma",
        "Papers.arxiv_2612_25799.TargetCore.rJet",
        "Papers.arxiv_2612_25799.TargetCore.cJet"
      ],
      "note": "Only Gamma_prime finite set definition/membership/positivity and pointwise sigma_prime formula subpart (lines 4082–4085). c_prime choice with c/c_prime in Z_{>=0}, general sigma_prime polynomiality, and global functorial rule existence/other items unproved. Keep in_progress."
    },
    {
      "unit_id": "prop:4294",
      "label": "prop-cy-jet-moduli",
      "start_line": 4294,
      "end_line": 4344,
      "suggested_status": "in_progress",
      "lean_declarations": [
        "Papers.arxiv_2612_25799.TargetCore.mem_gammaCYPrime",
        "Papers.arxiv_2612_25799.TargetCore.gammaCYPrime_pos_of_mem",
        "Papers.arxiv_2612_25799.TargetCore.gammaCYPrime_all_pos",
        "Papers.arxiv_2612_25799.TargetCore.targetPoly_C_scale",
        "Papers.arxiv_2612_25799.TargetCore.targetPoly_scale_eval",
        "Papers.arxiv_2612_25799.TargetCore.CY_rpow_mul_eval",
        "Papers.arxiv_2612_25799.TargetCore.eval_sigmaCYPrime",
        "Papers.arxiv_2612_25799.TargetCore.sigmaCYPrime_targetPoly",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_targetPoly",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_targetPoly_eq_rpow_mul",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly_of_nonneg",
        "Papers.arxiv_2612_25799.TargetCore.jetSigmaPolyAt_jet_targetPoly_eq_rpow_mul",
        "Papers.arxiv_2612_25799.TargetCore.cy_jet_sigma_full_chain",
        "Papers.arxiv_2612_25799.TargetCore.targetDataOfCY_gamma_iff",
        "Papers.arxiv_2612_25799.TargetCore.targetDataOfCY_sigma_eval",
        "Papers.arxiv_2612_25799.TargetCore.targetDataCYScaled_sigma_eval"
      ],
      "related_structures_and_defs": [
        "Papers.arxiv_2612_25799.TargetCore.gammaCYPrime",
        "Papers.arxiv_2612_25799.TargetCore.sigmaCYPrime",
        "Papers.arxiv_2612_25799.TargetCore.targetDataOfCY"
      ],
      "note": "Numeric and polynomial formulas subpart (lines 4323–4325, 4375, 4381–4383) completely proved for CY sigma(t)=v t^d (given 1+c_{d,m}t != 0 for rational-function evaluation; polynomial identity holds for all t). Geometric vanishing/local-freeness arguments, global rule existence and items (2)(3) unproved. Keep in_progress."
    },
    {
      "unit_id": "lem:862",
      "label": "lem-etale-sheafification-coarse",
      "start_line": 862,
      "end_line": 884,
      "suggested_status": "unmapped",
      "lean_declarations": [],
      "related_structures_and_defs": [],
      "note": "Etale sheafification/stackification lemma (lem-etale-sheafification-coarse) outside formalized subpart; keep unmapped."
    },
    {
      "unit_id": "prop:1070",
      "label": "prop-rule-natural-transformation",
      "start_line": 1070,
      "end_line": 1093,
      "suggested_status": "unmapped",
      "lean_declarations": [],
      "related_structures_and_defs": [],
      "note": "Natural transformation proposition (prop-rule-natural-transformation, after line 1068) not covered in this round; keep unmapped."
    }
  ]
}
```

### 4.3 Prose 定义范围的 `structure`/`def`、非空小模型实例定理与起止行号（JSON）
供 paper-owner 写入 `content_kind == "definition"` 的 `prose_block`/`display_block` 单位并标 `in_progress` 使用：
- `start_line`/`end_line` 为原稿起止行号；
- `overlapping_definition_unit_ids` 列出与 `[start_line, end_line]` 相交且 `content_kind == "definition"` 的全部 `unit.id`（`all_overlapping_unit_ids` 另列所有相交单位）；
- `lean_structures_and_defs` 为对应 `structure`/`def` 全名；`small_model_witness_theorems` 为**已证明的非空小模型成员见证 `theorem` 全名**；`small_model_instance_defs` 为对应的非空实例 `def` 全名；`proved_support_theorems` 为相关已证代数/规则定理全名（供需要填充 `lean_declarations` 时选用）。

```json
{
  "block_type": "TargetCore.prose_definition_mappings",
  "schema_version": "2.0.0",
  "instructions": "For each entry, paper-owner can map into overlapping schema-v2 units (in particular content_kind == \"definition\" units listed in overlapping_definition_unit_ids) and set status to \"in_progress\" with lean_declarations drawn from these verified full names. No entry claims full external geometric theory from first principles.",
  "prose_ranges": [
    {
      "v1_prose_label": "prose:735-780 (also includes Phi_c setup at 735–739)",
      "start_line": 735,
      "end_line": 780,
      "suggested_status_for_definition_units": "in_progress",
      "content_kind_target": "definition",
      "overlapping_definition_unit_ids": [
        "prose_block:739",
        "prose_block:743"
      ],
      "all_overlapping_unit_ids": [
        "display_block:735",
        "prose_block:739",
        "display_block:740",
        "prose_block:743",
        "display_block:752",
        "prose_block:755",
        "display_block:757",
        "prose_block:761",
        "prose_block:766",
        "display_block:768",
        "prose_block:771",
        "prose_block:773",
        "display_block:775",
        "prose_block:779"
      ],
      "lean_structures_and_defs": [
        "Papers.arxiv_2612_25799.TargetCore.NumericalData",
        "Papers.arxiv_2612_25799.TargetCore.GeometryTheory",
        "Papers.arxiv_2612_25799.TargetCore.ModelData",
        "Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalMember",
        "Papers.arxiv_2612_25799.TargetCore.ZeroDimFibreConvention",
        "Papers.arxiv_2612_25799.TargetCore.PolarisedMinimalModel"
      ],
      "small_model_witness_theorems": [
        "Papers.arxiv_2612_25799.TargetCore.mem_coeffSet_self",
        "Papers.arxiv_2612_25799.TargetCore.zero_le_of_mem_coeffSet",
        "Papers.arxiv_2612_25799.TargetCore.toyModelData_member",
        "Papers.arxiv_2612_25799.TargetCore.toyModelData_zero_dim_conv",
        "Papers.arxiv_2612_25799.TargetCore.toyModelData_zero_dim_fibre_exists",
        "Papers.arxiv_2612_25799.TargetCore.toyModelCY_hCY",
        "Papers.arxiv_2612_25799.TargetCore.toyModelCY_member",
        "Papers.arxiv_2612_25799.TargetCore.toy_CY_volume_conclusions"
      ],
      "small_model_instance_defs": [
        "Papers.arxiv_2612_25799.TargetCore.sourceDataTwo",
        "Papers.arxiv_2612_25799.TargetCore.unitGamma",
        "Papers.arxiv_2612_25799.TargetCore.toyModelData",
        "Papers.arxiv_2612_25799.TargetCore.toyModelCY",
        "Papers.arxiv_2612_25799.TargetCore.toyPolarisedMinimalModel"
      ],
      "proved_support_theorems": [
        "Papers.arxiv_2612_25799.TargetCore.targetPoly_natDegree_le",
        "Papers.arxiv_2612_25799.TargetCore.targetPoly_natDegree_eq",
        "Papers.arxiv_2612_25799.TargetCore.cy_sigma_eq_poly_of_small_t",
        "Papers.arxiv_2612_25799.TargetCore.cy_sigma_natDegree",
        "Papers.arxiv_2612_25799.TargetCore.cy_sigma_eval_pos",
        "Papers.arxiv_2612_25799.TargetCore.sigma_eq_targetPoly_of_CY",
        "Papers.arxiv_2612_25799.TargetCore.sigma_eval_eventually_of_CY",
        "Papers.arxiv_2612_25799.TargetCore.volGlobal_eq_of_volPoly_eq",
        "Papers.arxiv_2612_25799.TargetCore.cy_vol_mem_Gamma_and_sigma"
      ],
      "note": "Lines 734–780 polarised minimal models Phi_c, six conditions, K_X+B numerically trivial volume (lines 766–777 algebraic consequences proved), zero-dimensional fibre convention (lines 779–780). External slc/Mumford predicates interface-ized via GeometryTheory; non-empty rational toy models proved."
    },
    {
      "v1_prose_label": "prose:785-838",
      "start_line": 785,
      "end_line": 838,
      "suggested_status_for_definition_units": "in_progress",
      "content_kind_target": "definition",
      "overlapping_definition_unit_ids": [
        "prose_block:785",
        "prose_block:789",
        "prose_block:805",
        "prose_block:818"
      ],
      "all_overlapping_unit_ids": [
        "prose_block:785",
        "display_block:786",
        "prose_block:789",
        "prose_block:805",
        "display_block:808",
        "prose_block:813",
        "prose_block:818",
        "display_block:819",
        "prose_block:822",
        "prose_block:831",
        "display_block:832",
        "prose_block:837"
      ],
      "lean_structures_and_defs": [
        "Papers.arxiv_2612_25799.TargetCore.FamilyData",
        "Papers.arxiv_2612_25799.TargetCore.FamilyMemberPred",
        "Papers.arxiv_2612_25799.TargetCore.PolarisedFamily",
        "Papers.arxiv_2612_25799.TargetCore.FamilyIsomorphism",
        "Papers.arxiv_2612_25799.TargetCore.FamilyIsoPreserving",
        "Papers.arxiv_2612_25799.TargetCore.FamilyIsomorphism.id",
        "Papers.arxiv_2612_25799.TargetCore.FamilyIsomorphism.comp",
        "Papers.arxiv_2612_25799.TargetCore.Subfunctor",
        "Papers.arxiv_2612_25799.TargetCore.subfunctorInter",
        "Papers.arxiv_2612_25799.TargetCore.LCFamilyMem",
        "Papers.arxiv_2612_25799.TargetCore.KltFamilyMem",
        "Papers.arxiv_2612_25799.TargetCore.subfunctorLC",
        "Papers.arxiv_2612_25799.TargetCore.subfunctorKlt"
      ],
      "small_model_witness_theorems": [
        "Papers.arxiv_2612_25799.TargetCore.familyIsoPreserving_id",
        "Papers.arxiv_2612_25799.TargetCore.familyIsoPreserving_comp",
        "Papers.arxiv_2612_25799.TargetCore.KltFamilyMem.toLC",
        "Papers.arxiv_2612_25799.TargetCore.toyFamilyMember",
        "Papers.arxiv_2612_25799.TargetCore.toyPolarisedFamily_boundary",
        "Papers.arxiv_2612_25799.TargetCore.toyFamilyIsoPreserving",
        "Papers.arxiv_2612_25799.TargetCore.toyKltFamilyMem",
        "Papers.arxiv_2612_25799.TargetCore.toyLCFamilyMem",
        "Papers.arxiv_2612_25799.TargetCore.toyKltSubfunctor_mem",
        "Papers.arxiv_2612_25799.TargetCore.toyLCSubfunctor_mem",
        "Papers.arxiv_2612_25799.TargetCore.toyKltSubfunctor_mem_le_ambient",
        "Papers.arxiv_2612_25799.TargetCore.toyInterSubfunctor_mem"
      ],
      "small_model_instance_defs": [
        "Papers.arxiv_2612_25799.TargetCore.toyFamilyData",
        "Papers.arxiv_2612_25799.TargetCore.toyFamilyIsomorphism",
        "Papers.arxiv_2612_25799.TargetCore.toyLCSubfunctor",
        "Papers.arxiv_2612_25799.TargetCore.toyKltSubfunctor",
        "Papers.arxiv_2612_25799.TargetCore.toyInterSubfunctor"
      ],
      "proved_support_theorems": [
        "Papers.arxiv_2612_25799.TargetCore.FamilyMemberPred.boundary_eq_smul",
        "Papers.arxiv_2612_25799.TargetCore.FamilyMemberPred.fibres_mem",
        "Papers.arxiv_2612_25799.TargetCore.Subfunctor.pullback_mem",
        "Papers.arxiv_2612_25799.TargetCore.Subfunctor.iter_pullback_mem"
      ],
      "note": "Partial interface coverage: family data/membership, B=c*M, MCl, isomorphism preserving B/A, Subfunctor closure, intersection, lc/klt subfunctors and klt->lc proved with non-empty witnesses. Full contravariant functor on Sch^{red,ln}_k, full groupoid category and etale sheafification/stackification unproved."
    },
    {
      "v1_prose_label": "prose:938-981 (v1 prose:938-981; line 934 subsection lead-in included per paper-owner request)",
      "start_line": 934,
      "end_line": 981,
      "suggested_status_for_definition_units": "in_progress",
      "content_kind_target": "definition",
      "overlapping_definition_unit_ids": [
        "prose_block:934",
        "prose_block:948",
        "prose_block:952",
        "prose_block:961",
        "prose_block:965",
        "prose_block:978"
      ],
      "all_overlapping_unit_ids": [
        "prose_block:934",
        "prose_block:948",
        "display_block:949",
        "prose_block:952",
        "prose_block:961",
        "display_block:962",
        "prose_block:965",
        "prose_block:978"
      ],
      "lean_structures_and_defs": [
        "Papers.arxiv_2612_25799.TargetCore.StableMinimalModelMember",
        "Papers.arxiv_2612_25799.TargetCore.XiStableModelMemberFor",
        "Papers.arxiv_2612_25799.TargetCore.XiStableMinimalModelMember",
        "Papers.arxiv_2612_25799.TargetCore.StableModuliData",
        "Papers.arxiv_2612_25799.TargetCore.StableModuliData.ofNumericalData",
        "Papers.arxiv_2612_25799.TargetCore.StableFamilyData",
        "Papers.arxiv_2612_25799.TargetCore.SStableFamilyMem",
        "Papers.arxiv_2612_25799.TargetCore.S_Xi_Mem"
      ],
      "small_model_witness_theorems": [
        "Papers.arxiv_2612_25799.TargetCore.toy_stable_minimal_member",
        "Papers.arxiv_2612_25799.TargetCore.toy_xi_stable_minimal_member",
        "Papers.arxiv_2612_25799.TargetCore.toy_xi_stable_for_one",
        "Papers.arxiv_2612_25799.TargetCore.toy_S_Xi_Mem"
      ],
      "small_model_instance_defs": [
        "Papers.arxiv_2612_25799.TargetCore.toyStableFamilyXi",
        "Papers.arxiv_2612_25799.TargetCore.sourceDataTwo"
      ],
      "proved_support_theorems": [
        "Papers.arxiv_2612_25799.TargetCore.XiStableMinimalModelMember_eq_for",
        "Papers.arxiv_2612_25799.TargetCore.XiStableModelMemberFor_of_coeffSet_subset",
        "Papers.arxiv_2612_25799.TargetCore.XiStableModelMemberFor_of_nat_mul"
      ],
      "note": "Lines 934–981 (stable minimal models, Xi-stable minimal models and S_slc(Xi) families). Membership conditions including Set.Ico 0 eps local stability proved with witnesses. External coarse moduli space existence at lines 980–981 (Birkar-Moduli Thm 1.14) unproved; note prose_block:978 spans 978–986 so keep in_progress."
    },
    {
      "v1_prose_label": "prose:1000-1068",
      "start_line": 1000,
      "end_line": 1068,
      "suggested_status_for_definition_units": "in_progress",
      "content_kind_target": "definition",
      "overlapping_definition_unit_ids": [
        "display_block:1027",
        "prose_block:1033"
      ],
      "all_overlapping_unit_ids": [
        "prose_block:1000",
        "display_block:1002",
        "prose_block:1005",
        "display_block:1006",
        "prose_block:1009",
        "prose_block:1012",
        "display_block:1013",
        "prose_block:1017",
        "display_block:1018",
        "prose_block:1021",
        "display_block:1022",
        "prose_block:1026",
        "display_block:1027",
        "prose_block:1033",
        "display_block:1035",
        "prose_block:1038",
        "display_block:1039",
        "prose_block:1042",
        "display_block:1045",
        "prose_block:1048",
        "display_block:1052",
        "prose_block:1057",
        "prose_block:1065"
      ],
      "lean_structures_and_defs": [
        "Papers.arxiv_2612_25799.TargetCore.TargetNumericalData",
        "Papers.arxiv_2612_25799.TargetCore.S_XiPrime_ModuliData",
        "Papers.arxiv_2612_25799.TargetCore.S_XiPrime_Mem",
        "Papers.arxiv_2612_25799.TargetCore.SRuleTargetModuli",
        "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule",
        "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Dout",
        "Papers.arxiv_2612_25799.TargetCore.StableFamilyData",
        "Papers.arxiv_2612_25799.TargetCore.SStableFamilyMem"
      ],
      "small_model_witness_theorems": [
        "Papers.arxiv_2612_25799.TargetCore.toy_S_XiPrime_Mem",
        "Papers.arxiv_2612_25799.TargetCore.toyMkStable_target_mem",
        "Papers.arxiv_2612_25799.TargetCore.toyFamilyData_in_toyRuleInF",
        "Papers.arxiv_2612_25799.TargetCore.toyRule_Dout_value",
        "Papers.arxiv_2612_25799.TargetCore.toyRule_applied_target_mem",
        "Papers.arxiv_2612_25799.TargetCore.toyRule_baseChange_at_toyFamily"
      ],
      "small_model_instance_defs": [
        "Papers.arxiv_2612_25799.TargetCore.targetDataRule",
        "Papers.arxiv_2612_25799.TargetCore.targetDataZeroOverOne",
        "Papers.arxiv_2612_25799.TargetCore.targetDataRatioSix",
        "Papers.arxiv_2612_25799.TargetCore.toyStableFamilyXiPrime",
        "Papers.arxiv_2612_25799.TargetCore.toyFunctorialDivisorRule"
      ],
      "proved_support_theorems": [
        "Papers.arxiv_2612_25799.TargetCore.div_int_iff_mem_coeffSet",
        "Papers.arxiv_2612_25799.TargetCore.TargetNumericalData.coeffSet_subset",
        "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Dout_eq",
        "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Dout_effective",
        "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.Nout_mumford",
        "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.target_mem",
        "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.iso_invariant",
        "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.baseChange",
        "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.baseChange_twice",
        "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.baseChange_comp",
        "Papers.arxiv_2612_25799.TargetCore.FunctorialDivisorRule.iso_trans"
      ],
      "note": "Lines 1000–1068 target data Xi_prime (c/c_prime in Z_{>=0}), S_{Xi_prime} and functorial divisor rule with D_R = c_prime*N_R, Mumford/effectivity/target membership, isomorphism invariance and base-change compatibility. Adjacent prop:1070 outside this range unmapped."
    }
  ]
}
```

### 4.4 `True` 充数审计与载体类型如实说明
- **`True` 审计**：用 Python 剥离注释后扫描四个 `.lean` 文件中的独立单词 `True`，四个文件出现次数均为 **0**（实测 `TargetCoreData.lean: 0`、`TargetCoreVolume.lean: 0`、`TargetCoreModels.lean: 0`、`TargetCoreRules.lean: 0`）。所有 `structure` 的命题字段都是 `GeometryTheory` 具体谓词应用于数据字段后的命题、`Set ℚ`/`Finset ℚ` 成员关系或真实等式（或接口上的逻辑蕴含 `lc_of_klt`），所有 `def ... : Prop` 成员条件都是显式 `And` 合取，没有任何 `True` 充数。
- **小模型实例真实证明**：`toyModelData_member`、`toyFamilyMember`、`toy_stable_minimal_member`、`toy_xi_stable_minimal_member`、`toy_S_Xi_Mem`、`toy_S_XiPrime_Mem`、`toyMkStable_target_mem` 等全部由 `refine`/`change`/`rw`/`norm_num`/`linarith`/`ring`/`field_simp` 等真实步骤证出，并由云端 `lake build` 与严格 `axiom-audit`（仅允许 `propext, Classical.choice, Quot.sound`）验证通过。小模型谓词不是恒真式：`toyLC_not_everywhere_true` 与 `toyKlt_not_everywhere_true` 给出了反例证明。
- **载体类型如实说明（供后续接入真实 `MCl`/`vol` 几何域参考）**：
  - 当前 `prose` 结构使用**抽象类型参数**，**不是**具体的 `Scheme` 类型：`ModelData (Obj Cls Div Z FIdx : Type*)`（`Obj` 代表底层空间/载体、`Cls` 代表类类型、`Div` 代表除子类型、`Z` 代表收缩目标类型、`FIdx` 代表一般纤维指标类型），`FamilyData`/`StableFamilyData` 另加抽象基参数 `Base` 与几何点参数 `GP : Type*`。
  - `Div` 上的加法和有理数乘通过 `[AddCommGroup Div] [Module ℚ Div]` 抽象表达，**未直接绑定具体概形的除子群、`Pic`/`MCl(X/S)` 函子或真实几何 `vol`**；`K_{X/S}+B` 全局 `Q`-Cartier、Mumford 类/除子、局部稳定等均以 `GeometryTheory` 的谓词接口表达。系数条件 `q ∈ coeffSet Ξ.c`、区间 `Set.Ioo`/`Set.Ico`、多项式 `volPoly : Polynomial ℚ` 与等式 `volPoly.eval t = Ξ.sigma.eval t` 则是真实 Mathlib 类型与命题。
  - 非空小模型实例把抽象载体全部特化为**有理数域 `ℚ`**（`Obj = Cls = Div = Z = Base = ℚ`，`GP = FIdx = ℕ`），`GeometryTheory` 谓词特化为有理不等式、`∃ n : ℕ, q = n` 整数表示与等式，并非真实概形几何模型。后续接入真实 `Scheme`/`MCl`/`vol` 几何时，可把 `Obj` 替换为概形参数、`Cls` 替换为对应 `MCl` 类类型、`Div` 替换为除子加群并赋予 `[AddCommGroup Div] [Module ℚ Div]` 实例，提供真实的 `GeometryTheory` 实例与 `volF`/`volPoly`/`volGlobal` 数据即可，成员谓词 `def` 与已证代数定理无需改变形式。

## 5. 下一轮规则层接口建议（`FunctorialDivisorRule` / `PseudoFunctorialDivisorRule` 的 Sigma 环境绑定方案）

> 本节按主代理（paper-owner 协调方）设计补充记录，供下一轮规则层（严格版 `FunctorialDivisorRule` 的增强包装与伪函子版 `PseudoFunctorialDivisorRule`）参考。按主代理指示，PR #5 中已验证全绿的 Lean 代码**不因此重构**，仅在本文档记录设计方案。

### 5.1 要解决的问题
当源 `SourceObj S` 中有多个不同的环境族 `X/S`（每个 `x` 对应自己的 `X_x`）时，若除子类型写成只依赖 `S` 的单一类型 `Div S`（所有 `x` 共用固定概形上的同一个除子类型），规则给 `x` 赋出的除子未必真正属于 `x` 的环境 `X_x`。原稿行 1065 指出规则**保留 `(X, B)`、只把极化类 `A` 替换为 `D_{\mathfrak R}`**，因此源和目标都可以建立在同一个环境族依赖函数/Sigma 类型之上，使除子类型与其所属环境 `x` 显式绑定。

### 5.2 Sigma 包装核心类型与转换函数（Lean 代码示意）
```text
SourceObj S := F.obj (op S)                                   -- 源极化对族（同构类或对象类型）
Div S       := Σ (x : SourceObj S), LocalDivisorSpace x       -- 除子与其所属环境 x 绑定
TargetObj S := {d : Div S // TargetPredicate d}               -- S_{Ξ'}(S) 的元素（自带环境与除子）

smmObj (x : SourceObj S) (d : Div S) : Prop := (d.1 = x) ∧ TargetPredicate d
toSMM  (x) (d) (h : smmObj x d) : TargetObj S := ⟨d, h.2⟩
```

### 5.3 设计优点与忠实性约束
1. **`toSMM` 输出的底层值就是 `d` 本身（含 `d.2` 除子）**：不存在忽略输入 `D` 的代理（proxy）问题；`d.1 = x` 保证输出对象仍附着在输入环境 `x` 上。**忠实性红线**：`smmObj x d` 只是“除子属于环境 `x` 且满足 `TargetPredicate`”的兼容谓词，绝不替代 `TargetPredicate` 本身；`TargetPredicate` 必须继续是真实的 `S_{Ξ'}` 成员条件合取（如本 worker `S_XiPrime_Mem` / `SStableFamilyMem` 的真实谓词），不能把外部 `smmObj` 代理当作 Birkar `S_{Ξ'}` 的完整定义。
2. **`TargetPredicate d` 只读 `d.1`（环境）与 `d.2`（除子）**：由于 `d` 本身自带环境信息，`toSMM` 中无需任何依赖类型转换（transport/cast）。
3. **Sigma 层除子拉回自动对齐环境**：
   ```text
   divPullback g ⟨y, D⟩ := ⟨pullbackEnv g y, pullbackD D⟩
   ```
   其中 `pullbackEnv g y` 就是 `F.map g.op y` 对应的环境像，从而保证拉回后 `d.1` 与目标环境自动一致；`TargetPredicate` 只需验证在基变换下保持（这本来就是原文条件 (3) 要验证的内容）。

### 5.4 伪函子版（`PseudoFunctorialDivisorRule`）的基变换放宽思路
- `DivIso` 定义为**真实的除子同构/等价**（例如在本 worker 使用的 `[AddCommGroup Div] [Module ℚ Div]` 模型上定义 `DivIso` 结构或直接使用 Mathlib 线性等价 `≃ₗ[ℚ]` / `LinearEquiv`），不使用空泛谓词。
- 把伪函子版的基变换条件从严格等号 `D (assign T (pull g x)) = divPullback g (D (assign S x))` 放宽为**真实除子等价 / 线性同构关系**（对应原文 Axiom 3 在除子层面的拉回一致；硬等式情形即为本 PR #5 `hBaseChange` 的严格版本）。
- `TargetObj` 作为 subtype `{d // TargetPredicate d}`，在需要比较两个目标对象时可用 `Subtype.ext` 配合“`DivIso` 保持 `TargetPredicate`”的引理（例如相等或等价下的成员传递假设）处理，同时保持底层除子属于正确环境。

### 5.5 依赖约束与和本 PR #5 的关系
- **严禁 `import Aglib` 或修改 `lakefile.toml` / `lake-manifest.json` 引入 Aglib**：主代理提及的 Aglib `CartierZeroDivisorObj` **仅作设计参考**；本仓库依赖中没有 Aglib。所有环境局部除子空间用自定义类型参数 `LocalDivisorSpace`，同构映射用 Mathlib 自带的 `LinearEquiv`（`≃ₗ[ℚ]`）即可。
- **与本 PR #5 已有代码的衔接**：PR #5 的 `FunctorialDivisorRule` 对抽象 `Fam`、`inF`、`pullFam`、`pullDiv` 已给出 `Dout := Ξ'.cp • Nout`、严格同构不变 `hIso` 与严格基变换相容 `hBaseChange`，并已证明复合/传递性质。下一轮若要把多个不同环境 `X_x` 统一到同一 Sigma 类型上，可直接令 `Fam` 取相应的 Sigma 族类型，或把 `Dout`/`Nout` 包装为 `Sigma` 值并令 `TargetPredicate` 采用本 worker 的 `S_XiPrime_Mem`/`SStableFamilyMem` 真实成员条件，再在其上定义 `PseudoFunctorialDivisorRule` 的 `DivIso` 关系字段，无需推翻现有 `TargetCore*.lean` 声明。
