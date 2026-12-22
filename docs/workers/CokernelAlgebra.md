# Worker CokernelAlgebra 报告（§4 Sheaf cokernel rules 纯代数核心）

- **Worker**: Worker CokernelAlgebra（独立 Lean 4 章节证明 worker）
- **分支**: `worker/cokernel-algebra`
- **PR**: https://github.com/id5463/birkar-2026-functorial-divisor-rules/pull/3
- **代码部分最后一次云端 CI 绿色 commit**: `64e4dcce15fbe8474a022587156acc95a86886db`
- **代码部分绿色云端 CI run**: https://github.com/id5463/birkar-2026-functorial-divisor-rules/actions/runs/50989970977
- **最终 head commit 与最终 CI 验证**: 本报告为纯文档文件（`docs/workers/CokernelAlgebra.md`），不改变任何 `.lean` 源码字节或哈希；包含本文件的最终 head commit SHA 与该 commit 的绿色云端 run URL 见 PR #3 头部状态检查与最终 worker 汇报。
- **模块文件（均在 `Papers/arxiv_2612_25799/` 平铺，模块前缀 `Papers.arxiv_2612_25799.`，全部声明位于命名空间 `Papers.arxiv_2612_25799.CokernelAlgebra` 下）**:
  - `CokernelAlgebraFitting.lean`
  - `CokernelAlgebraBaseChange.lean`
  - `CokernelAlgebraDiagonal.lean`

## 合规性与证明公理承诺

- 所有定理零 `sorry`、零 `admit`、零自定义公理、零 megatheorem，未使用 `native_decide` 或 `Lean.ofReduceBool`；全部为普通内核可检验证明。
- 只使用 Lean/Mathlib 标准三公理 `propext, Classical.choice, Quot.sound`，由 CI 严格 `axiom-audit --allow propext,Classical.choice,Quot.sound --root Papers.arxiv_2612_25799 --modules-from Papers` 与 `Audit.lean` 云端验证通过。
- 严格遵守本地零 Lean 编译红线：本机未运行任何 `lake`/`lean` 构建或测试命令，全部 Lean 编译、公理审计、`verify_repo.py` 只在 GitHub Actions 云端运行。
- 未修改任何他人或公共文件（`paper-map.json`、`proof-manifest.json`、`Audit.lean`、`Basic.lean`、脚本与工作流均未改动）。未提交任何 `.tex`、`.pdf` 或 `.source/` 文件；原创 Lean 代码遵循仓库 MITNC-1.0。
- 所有跨库调用（TauCeti `fittingIdeal`/`minorsIdeal` 定理、Mathlib 行列式/伴随矩阵/商模/长度引理）均在编码前通过 `gh api` 核对固定 pin（mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`、TauCeti `8da081f38942c3b2b4930ac863f772106d6ef9d8`）上的确切名字与签名。

## 新增 Lean 声明完整清单（按文件分组）

### `CokernelAlgebraFitting.lean`（共 28 个声明，对应 TeX 1845–1904 (prop:1845), 证明行 1922–1953；部分标量不变性声明对应 `constr:1986` 行 2047–2053）

- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_mulVecLin_eq_span_det` — 矩阵平方表现的 `Fitt_0` 等于行列式主理想 `Ideal.span {A.det}`（包装 TauCeti 矩阵版定理）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_linearMap_eq_span_det` — 有限自由模自同态 `φ` 的余核 `Fitt_0` 等于 `Ideal.span {φ.det}`（包装 TauCeti 线性映射版定理）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_eq_bot_iff_det_eq_zero` — 平方余核的 `Fitt_0 = ⊥` 当且仅当 `A.det = 0`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_eq_top_iff_isUnit_det` — 平方余核的 `Fitt_0 = ⊤` 当且仅当 `IsUnit A.det`（局部行列式方程理想平凡准则）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_eq_top_iff_isUnit_det` — 行列式理想 `Ideal.span {A.det} = ⊤ ↔ IsUnit A.det`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_eq_bot_iff_det_eq_zero` — 行列式理想 `Ideal.span {A.det} = ⊥ ↔ A.det = 0`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_mul_matrix` — 矩阵乘积的行列式理想乘法公式：`Ideal.span {(B * A).det} = Ideal.span {B.det} * Ideal.span {A.det}`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_mul_matrix_le_det_right` — 复合消去包含：`(B * A)` 的行列式理想包含于 `A` 的行列式理想。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_mul_matrix_le_det_left` — 复合消去包含：`(A * B)` 的行列式理想包含于 `A` 的行列式理想。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_unit_mul_eq` — 左乘行列式为单位的矩阵 `U` 不改变行列式理想。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_mul_unit_eq` — 右乘行列式为单位的矩阵 `V` 不改变行列式理想。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_change_basis_eq` — 同时更换行列基（两侧乘 `U, V` 且行列式皆为单位）下行列式理想不变（对应行 1930 “Changing the bases only multiplies the determinant by a unit”）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.det_change_basis_eq_unit_mul` — 换基后行列式精确等于 `A.det` 乘以环 `R` 的某个单位 `u : Rˣ`（存在性给出）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_conj_of_mul_eq_one` — 由互逆矩阵 `U, V`（`U * V = 1`、`V * U = 1`）共轭不改变行列式理想。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_conj_nonsing_inv_eq` — 可逆矩阵共轭 `U * A * U⁻¹` 保持行列式理想不变。
- `Papers.arxiv_2612_25799.CokernelAlgebra.linearMap_det_conj_eq` — 线性自同构共轭下 `LinearMap.det` 数值不变（包装 `LinearMap.det_conj`）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_conj_linearEquiv_eq` — 线性等价共轭下 `LinearMap.det` 生成的主理想不变。
- `Papers.arxiv_2612_25799.CokernelAlgebra.minorsIdeal_map_finrank_eq_span_det_mul` — 最大子式理想在自同态映射下的乘积公式：`minorsIdeal` 乘以 `Ideal.span {φ.det}`（包装 `LinearMap.minorsIdeal_map_finrank`）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.minorsIdeal_range_mulVecLin_eq_span_det` — `A.mulVecLin` 的值域子模的最大子式理想恰为 `Ideal.span {A.det}`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.minorsIdeal_map_mulVecLin_finrank` — 矩阵映射子模后的最大子式理想公式（显式以 `A.det` 表达）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_le_annihilator_coker` — 行列式理想包含于平方余核的模零化子 `Module.annihilator`（对应 Fitting 零化余核，包装 `fittingIdeal_zero_le_annihilator`）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.det_smul_mem_range_mulVec` — 初等 Cramer/伴随矩阵证明：对任意向量 `v`，`A.det • v` 都在 `A.mulVec` 的值域中（`A * adjugate A = det A • 1`）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.linearMap_det_smul_mem_range` — 线性映射版 Cramer 消去：`φ.det • v ∈ LinearMap.range φ`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.det_mem_annihilator_coker` — 行列式理想中任意元素 `c` 都是平方余核的元素零化子（成员形式陈述）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_iff_ne_zero_in_field` — 域上元素可逆当且仅当非零（由互逆元与 `Units` 直接构造，不依赖外部名字猜测）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.det_smul_eq_unit_mul` — 矩阵乘以单位标量 `c` 后行列式等于 `c ^ card ι` 倍的单位乘积形式（存在 `u : Rˣ`）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_smul_unit_eq` — 矩阵乘以单位标量 `c` 不改变行列式理想（对应 `constr:1986` 证明中 `c_f` 为单位的情形）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_smul_ne_zero_field_eq` — 域上乘以非零标量不改变行列式理想（对应 `constr:1986` 行 2050 “Multiplication by a nonzero scalar does not change the associated divisor” 的矩阵理想核心）。

### `CokernelAlgebraBaseChange.lean`（共 23 个声明，对应 TeX 2070–2122 (prop:2070)，特别对应行 2108–2120 与证明行 2159–2162）

- `Papers.arxiv_2612_25799.CokernelAlgebra.det_map_eq` — 矩阵元素经环同态 `f` 映射后行列式满足 `(A.map f).det = f A.det`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_eq` — 行列式理想经 `Ideal.map f` 映射等于 `A.map f` 的行列式理想（局部行列式除子理想拉回交换的环论形式）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_map_matrix_eq` — 核心基变换定理：`Fitt_0`（平方余核）与任意交换环同态 `f` 的 `Ideal.map` 交换，对应 `prop:2070` 第 (2) 条的局部环论核心 `D_{g_X^* Φ} = g_X^* D_Φ`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.map_fittingIdeal_coker_eq_fittingIdeal_coker_map` — 上一条基变换交换等式的反向陈述（拉回 `Fitt_0` 等于基变换后矩阵的 `Fitt_0`）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_comp` — 两次拉回行列式理想等于沿复合环同态 `g.comp f` 一次拉回。
- `Papers.arxiv_2612_25799.CokernelAlgebra.matrix_map_comp` — 矩阵逐元映射的复合律：`(A.map f).map g = A.map (g.comp f)`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_double_eq` — 两次映射后的行列式理想等于复合映射矩阵的行列式理想。
- `Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_twice_map_eq` — 两次拉回行列式理想等于对 `A.map f` 的行列式理想再映射 `g`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_double_map_matrix_eq` — 两次拉回 `Fitt_0` 等于沿复合同态 `g.comp f` 的一次拉回 `Fitt_0`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_comp_map_matrix_eq` — 矩阵先 `f` 后 `g` 逐元映射所得余核的 `Fitt_0` 等于复合拉回行列式理想。
- `Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_det_map` — 单位行列式经任意环同态 `f` 映射后仍为单位（`IsUnit.map`）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_eq_top_of_isUnit_det` — 行列式为单位时，映射后的行列式理想为整环理想 `⊤`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_eq_top_of_eq_top` — 若原行列式理想为 `⊤`，其 `Ideal.map f` 像必为 `⊤`（无需满射假设，更强）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_eq_top_of_surjective` — 满射环同态下平凡行列式理想仍映射为平凡行列式理想（对应局部化/商环上 `D = 0` 保持）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_map_eq_top_of_isUnit_det` — 行列式为单位时，基变换后余核的 `Fitt_0` 为 `⊤`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_quotient_map_eq` — 基变换交换对自然商环映射 `R → R ⧸ I` 的特例（闭子概形/纤维限制行列式理想的局部代数影子）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.card_powersetCard_fin_univ` — `Fin N` 的 `r` 元列指标子集个数为 `Nat.choose N r`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.mem_powersetCard_fin_univ_iff` — 列指标子集属于 `powersetCard r` 当且仅当其基数等于 `r`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.card_powersetCard_univ_eq_choose` — 一般有限指标类型 `ι` 的 `r` 元子集个数公式 `(Fintype.card ι).choose r`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.minorsIdeal_le_of_le` — TauCeti 子模最大/一般子式理想关于阶数的反单调性：`k ≤ m → N.minorsIdeal m ≤ N.minorsIdeal k`（理想链 `I_m ⊆ I_k`）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.minorsIdeal_succ_le_of_step` — 相邻阶子式理想包含关系 `N.minorsIdeal (p + 1) ≤ N.minorsIdeal p`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.minorsIdeal_zero_eq_top_ideal` — 零阶子式理想为 `⊤`（理想链顶端）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_le_succ` — Fitting 理想关于指标单调递增 `Fitt_k(M) ≤ Fitt_{k+1}(M)`（TauCeti `fittingIdeal_monotone` 的一步形式）。

### `CokernelAlgebraDiagonal.lean`（共 26 个声明，对应 TeX 1845–1904 (prop:1845) 第 (2)(3) 条与证明行 1922–1943 的初等对角逐项核心）

- `Papers.arxiv_2612_25799.CokernelAlgebra.mem_range_diagonal_mulVecLin_iff` — 对角矩阵余核值域成员初等刻画：`x ∈ range (diag d).mulVecLin ↔ ∀ i, d i ∣ x i`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.exists_diagonal_mulVec_eq_iff` — 显式原像存在性刻画：`∃ c, diag(d) *ᵥ c = x ↔ ∀ i, d i ∣ x i`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.diagonalQuotientMap` — `def`：按坐标取商 `x ↦ (x i mod (d i))_i` 的 `R`-线性映射 `(ι → R) →ₗ[R] ∀ i, R ⧸ Ideal.span {d i}`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.diagonalQuotientMap_apply` — `diagonalQuotientMap` 在坐标 `i` 上的作用等于该分量的商投影。
- `Papers.arxiv_2612_25799.CokernelAlgebra.diagonalQuotientMap_surjective` — 逐坐标商投影映射 `diagonalQuotientMap` 是满射（用 `Submodule.mkQ_surjective` 逐坐标选取原像）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.ker_diagonalQuotientMap_eq_range` — 初等证明 `ker (diagonalQuotientMap d) = LinearMap.range (diag d).mulVecLin`（核恰为 `(d i)` 整除各分量的向量）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.diagonalCokerLinearEquiv` — `def`：对角余核显式线性等价 `((ι → R) ⧸ range (diag d).mulVecLin) ≃ₗ[R] ∀ i, R ⧸ Ideal.span {d i}`（第一同构定理，不依赖 Smith 标准型存在性）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_diagonal_eq_span_prod` — 对角矩阵行列式理想 `Ideal.span {(diag d).det} = Ideal.span {∏ i, d i}`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_diagonal_eq_prod_span_singleton` — 对角矩阵行列式理想分解为各主理想乘积：`Ideal.span {(diag d).det} = ∏ i, Ideal.span {d i}`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_diagonal_eq_span_prod` — 对角余核的 `Fitt_0` 等于 `Ideal.span {∏ i, d i}`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_pi_quot_span_eq_span_prod` — 乘积模 `∀ i, R ⧸ (d i)` 自身的 `Fitt_0` 也等于 `Ideal.span {∏ i, d i}`（由核/满射刻画独立推出）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_diagonal_eq_pi_quot` — 显式余核线性等价两端模的 `Fitt_0` 相等（线性等价保持 Fitting 理想）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.length_coker_diagonal_eq_sum_length` — 对角余核长度加性公式：`Module.length R (coker diag d) = ∑ i, Module.length R (R ⧸ (d i))`（`prop:1845` 第 (2) 条 `∑ aᵢ` 结构的代数影子）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_det_iff_isUnit_matrix` — 矩阵可逆 `IsUnit A` 当且仅当 `IsUnit A.det`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.surjective_mulVec_iff_isUnit_det` — 交换环上方阵作用 `A.mulVec` 满射当且仅当 `IsUnit A.det`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_det_of_surjective_mulVec` — 初等右逆证明：若 `A.mulVec` 满射，则存在 `B` 使 `A * B = 1`，从而 `A.det` 为单位（不依赖局部环假设）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_det_iff_exists_mul_eq_one` — `IsUnit A.det` 等价于存在双侧逆矩阵 `B`（`A * B = 1 ∧ B * A = 1`）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.bijective_mulVec_of_isUnit_det` — `IsUnit A.det` 推出 `A.mulVec` 双射（用非奇异逆矩阵 `A⁻¹` 给出显式左逆与右逆）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.bijective_mulVec_iff_surjective_mulVec` — 任意交换环上方阵 `A.mulVec` 的双射性与满射性等价（交换环的 Dedekind 有限性/行列式逆）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_det_iff_bijective_mulVec` — 核心局部同构准则：在任意交换环上 `IsUnit A.det ↔ Function.Bijective A.mulVec`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.range_eq_top_ker_eq_bot_iff_bijective_mulVec` — 值域为 `⊤` 且核为 `⊥` 当且仅当 `A.mulVec` 双射。
- `Papers.arxiv_2612_25799.CokernelAlgebra.span_det_eq_top_iff_range_eq_top_and_ker_eq_bot` — 行列式理想平凡 `Ideal.span {A.det} = ⊤` 等价于 `A.mulVecLin` 满射且单射（`range = ⊤ ∧ ker = ⊥`）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.localRing_span_det_eq_top_iff_bijective_mulVec` — 局部环上的 `prop:1845` 第 (3) 条代数形式：`Ideal.span {A.det} = ⊤ ↔ Function.Bijective A.mulVec`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.localRing_fittingIdeal_coker_eq_top_iff_bijective_mulVec` — 局部环上 `Fitt_0 (coker A) = ⊤ ↔ Function.Bijective A.mulVec`。
- `Papers.arxiv_2612_25799.CokernelAlgebra.field_det_ne_zero_iff_bijective_mulVec` — 域上 `A.det ≠ 0 ↔ Function.Bijective A.mulVec`（一般位置可逆性的纯代数核心）。
- `Papers.arxiv_2612_25799.CokernelAlgebra.field_span_det_eq_bot_iff_not_bijective_mulVec` — 域上 `Ideal.span {A.det} = ⊥ ↔ ¬Function.Bijective A.mulVec`。

## 与 `paper-map.json` 条目的对应、建议状态与未证边界

> 我遵守文件所有权约束，没有直接编辑 `paper-map.json`。以下给出 paper-owner 合并前同步 `paper-map.json` 时可直接采用的建议字段。**三个条目均只能标 `in_progress`，绝不能标 `proved`**，因为完整原环境的几何陈述尚未在 Lean 中形式化。

### 1. `prop:1845` — `prop-determinantal-divisor`（行 1845–1904）

- **建议 `status`**: `"in_progress"`，`"worker"`: `"CokernelAlgebra"`，`"cloud_run_url"` 填上述最终绿色 run URL。
- **建议 `lean_declarations`（本次直接对应此命题的声明，去重）**:
  ```json
  [
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_mulVecLin_eq_span_det",
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_linearMap_eq_span_det",
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_eq_bot_iff_det_eq_zero",
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_eq_top_iff_isUnit_det",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_eq_top_iff_isUnit_det",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_eq_bot_iff_det_eq_zero",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_mul_matrix",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_mul_matrix_le_det_right",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_mul_matrix_le_det_left",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_unit_mul_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_mul_unit_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_change_basis_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.det_change_basis_eq_unit_mul",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_conj_of_mul_eq_one",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_conj_nonsing_inv_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.linearMap_det_conj_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_conj_linearEquiv_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.minorsIdeal_map_finrank_eq_span_det_mul",
    "Papers.arxiv_2612_25799.CokernelAlgebra.minorsIdeal_range_mulVecLin_eq_span_det",
    "Papers.arxiv_2612_25799.CokernelAlgebra.minorsIdeal_map_mulVecLin_finrank",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_le_annihilator_coker",
    "Papers.arxiv_2612_25799.CokernelAlgebra.det_smul_mem_range_mulVec",
    "Papers.arxiv_2612_25799.CokernelAlgebra.linearMap_det_smul_mem_range",
    "Papers.arxiv_2612_25799.CokernelAlgebra.det_mem_annihilator_coker",
    "Papers.arxiv_2612_25799.CokernelAlgebra.mem_range_diagonal_mulVecLin_iff",
    "Papers.arxiv_2612_25799.CokernelAlgebra.exists_diagonal_mulVec_eq_iff",
    "Papers.arxiv_2612_25799.CokernelAlgebra.diagonalQuotientMap",
    "Papers.arxiv_2612_25799.CokernelAlgebra.diagonalQuotientMap_apply",
    "Papers.arxiv_2612_25799.CokernelAlgebra.diagonalQuotientMap_surjective",
    "Papers.arxiv_2612_25799.CokernelAlgebra.ker_diagonalQuotientMap_eq_range",
    "Papers.arxiv_2612_25799.CokernelAlgebra.diagonalCokerLinearEquiv",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_diagonal_eq_span_prod",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_diagonal_eq_prod_span_singleton",
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_diagonal_eq_span_prod",
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_pi_quot_span_eq_span_prod",
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_diagonal_eq_pi_quot",
    "Papers.arxiv_2612_25799.CokernelAlgebra.length_coker_diagonal_eq_sum_length",
    "Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_det_iff_isUnit_matrix",
    "Papers.arxiv_2612_25799.CokernelAlgebra.surjective_mulVec_iff_isUnit_det",
    "Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_det_of_surjective_mulVec",
    "Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_det_iff_exists_mul_eq_one",
    "Papers.arxiv_2612_25799.CokernelAlgebra.bijective_mulVec_of_isUnit_det",
    "Papers.arxiv_2612_25799.CokernelAlgebra.bijective_mulVec_iff_surjective_mulVec",
    "Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_det_iff_bijective_mulVec",
    "Papers.arxiv_2612_25799.CokernelAlgebra.range_eq_top_ker_eq_bot_iff_bijective_mulVec",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_eq_top_iff_range_eq_top_and_ker_eq_bot",
    "Papers.arxiv_2612_25799.CokernelAlgebra.localRing_span_det_eq_top_iff_bijective_mulVec",
    "Papers.arxiv_2612_25799.CokernelAlgebra.localRing_fittingIdeal_coker_eq_top_iff_bijective_mulVec",
    "Papers.arxiv_2612_25799.CokernelAlgebra.field_det_ne_zero_iff_bijective_mulVec",
    "Papers.arxiv_2612_25799.CokernelAlgebra.field_span_det_eq_bot_iff_not_bijective_mulVec"
  ]
  ```
- **已证实的局部代数部分**（对应原命题与证明中的哪些位置）：
  - 第 **(4)** 条的环论/局部自由核：`Fitt_0 (coker Φ) = (det A)` 的矩阵版（`fittingIdeal_coker_mulVecLin_eq_span_det`）与有限自由模线性映射版（`fittingIdeal_coker_linearMap_eq_span_det`），以及 `Fitt_0 = ⊥ ↔ det = 0`、`Fitt_0 = ⊤ ↔ IsUnit det`；
  - **行列式理想换基/共轭不变性**（对应行 1916–1920 与行 1930 “Changing the bases only multiplies the determinant by a unit”）：`span_det_change_basis_eq`、`det_change_basis_eq_unit_mul`、`span_det_conj_nonsing_inv_eq`、`linearMap_det_conj_eq`、`span_det_conj_linearEquiv_eq`，以及复合行列式理想乘法与包含关系（`span_det_mul_matrix`、`span_det_mul_matrix_le_det_right`、`span_det_mul_matrix_le_det_left`）；
  - **Fitt_0 零化余核与 Cramer 消去**：`span_det_le_annihilator_coker`、`det_smul_mem_range_mulVec`（初等 `A * adjugate A = det A • 1` 证明）等；最大子式映射公式 `minorsIdeal_map_finrank_eq_span_det_mul` 等；
  - 第 **(3)** 条 `D_Φ = 0 ↔ Φ is an isomorphism` 的**纯代数局部形式**：局部环上 `localRing_span_det_eq_top_iff_bijective_mulVec`、`localRing_fittingIdeal_coker_eq_top_iff_bijective_mulVec`，一般交换环上 `isUnit_det_iff_bijective_mulVec`、`span_det_eq_top_iff_range_eq_top_and_ker_eq_bot`、`bijective_mulVec_iff_surjective_mulVec`（满射即蕴含双射），以及域上 `field_det_ne_zero_iff_bijective_mulVec`；
  - 第 **(2)** 条 DVR 局部计算的 **Smith 对角核心（无条件对角版）**：显式商模分解线性等价 `diagonalCokerLinearEquiv`（`coker diag(d) ≃ₗ[R] ∀ i, R ⧸ (d i)`，通过 `ker_diagonalQuotientMap_eq_range` 与 `diagonalQuotientMap_surjective` 构造，无需假设 Smith 标准型定理）、行列式理想乘积分解（`span_det_diagonal_eq_prod_span_singleton`、`fittingIdeal_coker_diagonal_eq_span_prod`、`fittingIdeal_pi_quot_span_eq_span_prod`）与长度加性公式 `length_coker_diagonal_eq_sum_length`（`Module.length` 之和形式）。
- **尚未形式化、因此整体不能标 `proved` 的几何/深度代数内容**：
  1. 正规簇 `X`、凝聚自反层（coherent reflexive sheaves）`E, F`、秩 `r`、行列式层 `det E = (∧^r E)^{**}`、自反线丛 `M_Φ = (det F ⊗ (det E)^∨)^{**}` 的层论定义；
  2. 第 (1) 条：整体非零截面 `s_Φ ∈ H^0(X, M_Φ)`、有效 Weil 除子 `D_Φ`、`O_X(D_Φ) ≅ M_Φ` 的构造、在余维数 `≥ 2` 补集开集 `U` 上的局部自由化与 `D_Φ|_U = div(Φ|_U)`，以及自反层逆与截面的唯一延拓（行 1916–1920、1943 的 codim ≥ 2 延拓论证）；
  3. 第 (2) 条的完整原陈述：素除子 `P` 处离散赋值环 `O_{X,η_P}`、素除子重数 `mult_P D_Φ`（Weil 除子几何重数）与 `length_{O_{X,η_P}}(coker Φ_{η_P})` 的几何相等，以及一般矩阵在 DVR 上的 Smith 标准型存在性 `diag(t^{a_1},...,t^{a_r})`（我们证明了任意对角阵的长度公式，但未形式化 DVR 上化对角为标准型的存在定理，也未证明 `Module.length (R ⧸ (t^a)) = a`）；
  4. 第 (3) 条全局层同构性 `Φ` isomorphism 与全局 Weil 除子 `D_Φ = 0` 之间的等价（我们只证明了环上矩阵局部代数判据，未形式化“余维一处处为同构 ⇒ 由自反性延拓为全局同构”）；
  5. 第 (4) 条全局理想层等式 `I_{D_Φ} = Fitt_0(coker Φ)` 在概形上的层化/粘合（局部环主理想与局部自由矩阵 Fitt_0 的相容性、`Stacks` 层论机制）。

### 2. `prop:2070` — `prop-determinantal-divisors-families`（行 2070–2122）

- **建议 `status`**: `"in_progress"`，`"worker"`: `"CokernelAlgebra"`，`"cloud_run_url"` 填上述最终绿色 run URL。
- **建议 `lean_declarations`**（全部来自 `CokernelAlgebraBaseChange.lean` 的基变换/理想映射部分，不含子式计数也可一并附上；这里列出基变换核心声明）:
  ```json
  [
    "Papers.arxiv_2612_25799.CokernelAlgebra.det_map_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_map_matrix_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.map_fittingIdeal_coker_eq_fittingIdeal_coker_map",
    "Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_comp",
    "Papers.arxiv_2612_25799.CokernelAlgebra.matrix_map_comp",
    "Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_double_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_twice_map_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_double_map_matrix_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_comp_map_matrix_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_det_map",
    "Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_eq_top_of_isUnit_det",
    "Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_eq_top_of_eq_top",
    "Papers.arxiv_2612_25799.CokernelAlgebra.map_span_det_eq_top_of_surjective",
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_map_eq_top_of_isUnit_det",
    "Papers.arxiv_2612_25799.CokernelAlgebra.fittingIdeal_coker_quotient_map_eq"
  ]
  ```
- **已证实的局部代数部分**（对应行 2108–2120 的 (2)(3) 与证明行 2159–2162）：
  - 行列式与环同态交换：`(A.map f).det = f A.det`（`det_map_eq`）；行列式理想与 `Ideal.map` 交换（`map_span_det_eq`）；
  - 核心矩阵基变换交换：`Ideal.map f (Fitt_0 (coker A)) = Fitt_0 (coker (A.map f))`（`fittingIdeal_coker_map_matrix_eq` 及其反向版），即局部行列式/ `Fitt_0` 除子理想在任意环基变换下拉回不变；
  - 二次拉回与复合拉回一致性（`map_span_det_comp`、`matrix_map_comp`、`map_span_det_double_eq`、`map_span_det_twice_map_eq`、`fittingIdeal_coker_double_map_matrix_eq`、`fittingIdeal_coker_comp_map_matrix_eq`）；
  - 商环特例 `fittingIdeal_coker_quotient_map_eq`（限制到闭子环商环的行列式理想交换）与单位理想/满射保持引理（对应局部 `D = 0` 在拉回后保持）；
  - 最大子式指标计数（`powersetCard` 基数 `choose`）与 `k`-阶子式理想反单调链（展示子式理想链与 Fitting 指标单调性的纯代数背景）。
- **尚未形式化、因此整体不能标 `proved` 的几何内容**：
  1. 概形态射 `p : X → S`（平坦、局部有限表现、几何整纤维）、几何点 `s̄ → S`、纤维积拉回概形 `X_T` 与诱导态射 `g_X` 的概形论机制；
  2. 局部自由层 `E, F` 与其行列式线丛 `det E, det F`、线丛 `M_Φ` 与整体截面 `s_Φ = det Φ`、零点除子 `Z(s_Φ)` 的概形定义；
  3. 第 (1) 条：相对有效 Cartier 除子与相对平坦性——证明引用的外部文献 **Stacks Project Tag 062Y**（fibrewise Cartier criterion，TeX 行 2136–2138）未形式化，本 worker 亦未将其包装为外部 megatheorem；
  4. 第 (2)(3) 条的全局层/除子拉回等式 `D_{g_X^* Φ} = g_X^* D_Φ`、`D_Φ|_{X_{s̄}} = D_{Φ_{s̄}}`（我们证明的是局部环论中矩阵 `det` 主理想与 `Fitt_0` 在环同态下的交换，尚未提升为全局概形 Weil/Cartier 除子层拉回）。

### 3. `constr:1986` — `constr-canonically-determined-divisors`（行 1986–2030，证明行 2032–2056）

- **建议 `status`**: `"in_progress"`（因为已证明其证明中一个明确的代数步骤；若 paper-owner 希望只在完整 `process` 结构建好后才映射，也可暂时保留 `unmapped`，但下方代数定理确实存在且与行 2047–2053 一一对应）。
- **对应代数部分的 `lean_declarations`**（来自 `CokernelAlgebraFitting.lean`）：
  ```json
  [
    "Papers.arxiv_2612_25799.CokernelAlgebra.det_smul_eq_unit_mul",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_smul_unit_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.span_det_smul_ne_zero_field_eq",
    "Papers.arxiv_2612_25799.CokernelAlgebra.isUnit_iff_ne_zero_in_field"
  ]
  ```
- **已证部分**：证明行 2047–2053 的核心代数断言——`Φ_{X',A'}` 行列式截面相差标量 `c_f^r` 因子（矩阵版：单位标量 `c` 缩放矩阵后 `(c • A).det` 相差单位 `u : Rˣ`，见 `det_smul_eq_unit_mul`），且乘以非零/单位标量不改变行列式理想（即局部除子方程理想不变，`span_det_smul_unit_eq`、域上非零标量版 `span_det_smul_ne_zero_field_eq`）。
- **未证部分**：数据范畴/过程 `𝒞` 与 `Φ` 的函子性赋值、`E_{X,A}, F_{X,A}` 为非零凝聚自反层的对象结构、同构不变性假设中 `α_f, β_f` 及 `c_f ∈ k^*` 的层同构等式 `β_f ∘ Φ_{X',A'} = c_f f^* Φ_{X,A} ∘ α_f`、线丛同构 `M_{Φ_{X',A'}} ≃ f^* M_{Φ_{X,A}}`、以及全局 Weil 除子拉回等式 `D_{X',A'} = f^* D_{X,A}`（行 2023–2025）。

## 补充：合并最新 `origin/main`（schema-v2）后的条目定位与状态合规说明

- 已按 paper-owner 指示执行 `git fetch origin && git merge origin/main --no-edit`，将 `origin/main` 合并到本分支；合并只引入 paper-owner 在 `main` 上的文件（`paper-map.json` schema-v2、`scripts/verify_repo.py` 含 `if rel in pm['modules']:` 守卫、`scripts/source_partition.py` 及配套文档/指标文件），未改动本 worker 的任何 `.lean` 声明与哈希。
- 此前代码绿色 run（`50989970977`）与首个报告 commit 绿色 run（`50991641135`）就已经包含修复后的 `verify_repo.py`（`c453ad8` 早已在本分支历史中），上述 `WORKER_EXTRA_MODULES_JSON` 哈希保持不变。
- 在 `paper-map.json` schema `2.0.0`（`units` 全源不相交分区）下，三个条目均为 `unit_type: "theorem_env"`、`content_kind: "theorem"`，对应的 `id` 与 schema-v2 行跨度如下：

| `unit.id` | `label` | `unit_type` | `start_line`–`end_line`（schema v2） | 建议 `status` |
| --- | --- | --- | --- | --- |
| `prop:1845` | `prop-determinantal-divisor` | `theorem_env` | 1845–1905 | `in_progress` |
| `constr:1986` | `constr-canonically-determined-divisors` | `theorem_env` | 1986–2031 | `in_progress` |
| `prop:2070` | `prop-determinantal-divisors-families` | `theorem_env` | 2070–2123 | `in_progress` |

- 合规性说明：`scripts/source_partition.py` 的 `validate_units_policy` 对 `theorem_env` 允许状态为 `unmapped` / `in_progress` / `proved`；将上述 unit 设为 `in_progress` 并填入 `lean_declarations`、`worker`、`cloud_run_url` 后，`compute_stats` 中的 `theorems_proved`、`definitions_formalized`、`equations_proved`、`prose_connective_reviewed` 四个头部指标仍为 `0`，因此 `README.md`、`docs/NEXT.md`、`docs/SourceMap.md`、`formalization.yaml` 中 CI 强校验的指标行/块均无需改动（只需 paper-owner 同步更新 `paper-map.json` 的 `units` 进度字段与 `proof-manifest.json`）。
- 上文第 1/2/3 节标题中括号内的旧行号（1845–1904、2070–2122、1986–2030）为论文 `\end{...}` 所在行（v1 口径），在上表中同时给出了 schema-v2 unit 的完整行跨度，二者指向完全相同的三个 LaTeX 环境（`id` 完全一致）。
