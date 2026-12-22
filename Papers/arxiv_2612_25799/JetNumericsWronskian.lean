module
public import Mathlib
public import Papers.arxiv_2612_25799.JetNumerics

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace JetNumerics

/-- A strictly increasing natural sequence satisfies `i ≤ a i`. -/
theorem le_of_strictMono_nat {a : ℕ → ℕ} (ha : StrictMono a) (i : ℕ) : i ≤ a i :=
  ha.le_apply

/-- For a strictly increasing sequence indexed by `Fin (m + 1)`, `i ≤ a i`. -/
theorem fin_val_le_of_strictMono {m : ℕ} {a : Fin (m + 1) → ℕ} (ha : StrictMono a)
    (i : Fin (m + 1)) : (i : ℕ) ≤ a i := by
  have aux : ∀ k, (hk : k < m + 1) → k ≤ a ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have hk' : k < m + 1 := by omega
        have h1 := ih hk'
        have hlt : (⟨k, hk'⟩ : Fin (m + 1)) < ⟨k + 1, hk⟩ := by
          change k < k + 1
          omega
        have h2 : a ⟨k, hk'⟩ < a ⟨k + 1, hk⟩ := ha hlt
        omega
  exact aux i.val i.isLt

/-- Wronskian multiplicity `∑_{i=0}^m (a i - i)` as a natural sum (paper line 6751). -/
def wronskianMultiplicity (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), (a i - i)

/-- Natural truncated-subtraction sum formula using `i ≤ a i`. -/
theorem wronskianMultiplicity_eq_sub (a : ℕ → ℕ) (m : ℕ) (ha : StrictMono a) :
    wronskianMultiplicity a m =
      (∑ i ∈ Finset.range (m + 1), a i) - ∑ i ∈ Finset.range (m + 1), i := by
  unfold wronskianMultiplicity
  exact Finset.sum_tsub_distrib (Finset.range (m + 1)) (f := a) (g := fun i => i)
    (fun i _ => le_of_strictMono_nat ha i)

/-- Untruncated integer multiplicity sum identity over `range (m + 1)`. -/
theorem sum_wronskianMultiplicity_int (a : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), ((a i : ℤ) - (i : ℤ)) =
      (∑ i ∈ Finset.range (m + 1), (a i : ℤ)) - ∑ i ∈ Finset.range (m + 1), (i : ℤ) := by
  simp only [Finset.sum_sub_distrib]

/-- Multiplicity sum for a sequence indexed by `Fin (m + 1)` (indices `0, ..., m`). -/
def wronskianMultiplicityFin {m : ℕ} (a : Fin (m + 1) → ℕ) : ℕ :=
  ∑ i : Fin (m + 1), (a i - (i : ℕ))

theorem wronskianMultiplicityFin_eq_sub {m : ℕ} (a : Fin (m + 1) → ℕ) (ha : StrictMono a) :
    wronskianMultiplicityFin a =
      (∑ i : Fin (m + 1), a i) - ∑ i : Fin (m + 1), (i : ℕ) := by
  unfold wronskianMultiplicityFin
  exact Finset.sum_tsub_distrib Finset.univ (f := a) (g := fun i => (i : ℕ))
    (fun i _ => fin_val_le_of_strictMono ha i)

theorem sum_fin_wronskianMultiplicity_int {m : ℕ} (a : Fin (m + 1) → ℕ) :
    ∑ i : Fin (m + 1), ((a i : ℤ) - ((i : ℕ) : ℤ)) =
      (∑ i : Fin (m + 1), (a i : ℤ)) - ∑ i : Fin (m + 1), ((i : ℕ) : ℤ) := by
  simp only [Finset.sum_sub_distrib]

/-- Integer degree formula `deg R_m = (m+1)(ℓ + m(g-1))` from `r_{1,m}` and `c_{1,m}` (lines 6735, 6850). -/
theorem wronskian_degree_int (m : ℕ) (g ℓ : ℤ) :
    ((m : ℤ) + 1) * (ℓ + (m : ℤ) * (g - 1)) =
      (r 1 m : ℤ) * ℓ + (c 1 m : ℤ) * (2 * g - 2) := by
  have h2 : (2 : ℤ) * (c 1 m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast two_mul_c_one m
  rw [r_one]
  push_cast
  linear_combination (1 - g) * h2

/-- Rational degree formula `(m+1)(ℓ + m(g-1)) = r_{1,m} ℓ + c_{1,m}(2g - 2)`. -/
theorem wronskian_degree_rat (m : ℕ) (g ℓ : ℚ) :
    ((m : ℚ) + 1) * (ℓ + (m : ℚ) * (g - 1)) =
      (r 1 m : ℚ) * ℓ + (c 1 m : ℚ) * (2 * g - 2) := by
  have h2 : (2 : ℚ) * (c 1 m : ℚ) = (m : ℚ) * ((m : ℚ) + 1) := by
    exact_mod_cast two_mul_c_one m
  rw [r_one]
  push_cast
  linear_combination (1 - g) * h2

/-- Degree homomorphism applied to the jet divisor coefficient combination `r • A + c • K`. -/
theorem deg_Rlin_rat {V : Type*} [AddCommGroup V] (deg : V →+ ℚ) (d m : ℕ) (A K : V) :
    deg (Rlin d m A K) = (r d m : ℚ) * deg A + (c d m : ℚ) * deg K := by
  simp only [Rlin, map_add, map_nsmul, nsmul_eq_mul]

/-- On a curve (`d = 1`), `deg (Rlin 1 m A K)` equals `(m + 1)(ℓ + m(g - 1))` when
`deg A = ℓ` and `deg K = 2g - 2`. -/
theorem deg_Rlin_curve_formula {V : Type*} [AddCommGroup V] (deg : V →+ ℚ) (m : ℕ) (A K : V)
    (g ℓ : ℚ) (hA : deg A = ℓ) (hK : deg K = 2 * g - 2) :
    deg (Rlin 1 m A K) = ((m : ℚ) + 1) * (ℓ + (m : ℚ) * (g - 1)) := by
  rw [deg_Rlin_rat, hA, hK]
  exact (wronskian_degree_rat m g ℓ).symm

/-- Genus-one `m = ℓ - 1` from `m + 1 = ℓ` (paper line 6882, 6896). -/
theorem genus_one_m_eq_pred {m ℓ : ℕ} (h : m + 1 = ℓ) : m = ℓ - 1 := by omega

theorem genus_one_m_eq_pred_int {m : ℕ} {ℓ : ℤ} (h : (m : ℤ) + 1 = ℓ) : (m : ℤ) = ℓ - 1 := by
  omega

/-- Genus-one relative Wronskian degree `(m + 1)(ℓ + m(1 - 1)) = ℓ^2` given `m + 1 = ℓ`. -/
theorem wronskian_degree_genus_one_int {m : ℕ} {ℓ : ℤ} (h : (m : ℤ) + 1 = ℓ) :
    ((m : ℤ) + 1) * (ℓ + (m : ℤ) * ((1 : ℤ) - 1)) = ℓ ^ 2 := by
  rw [h] <;> ring

theorem wronskian_degree_genus_one_rat {m : ℕ} {ℓ : ℚ} (h : (m : ℚ) + 1 = ℓ) :
    ((m : ℚ) + 1) * (ℓ + (m : ℚ) * ((1 : ℚ) - 1)) = ℓ ^ 2 := by
  rw [h] <;> ring

/-- Genus-one degree `ℓ^2` expressed directly with `r_{1,m}` and `c_{1,m}` coefficients. -/
theorem wronskian_rc_degree_genus_one_int {m : ℕ} {ℓ : ℤ} (h : (m : ℤ) + 1 = ℓ) :
    (r 1 m : ℤ) * ℓ + (c 1 m : ℤ) * (2 * (1 : ℤ) - 2) = ℓ ^ 2 := by
  rw [← wronskian_degree_int m (1 : ℤ) ℓ]
  rw [h] <;> ring

/-- Special values `m = 2`, `ℓ = 3`, genus `1`: degree `= 3^2 = 9`. -/
theorem genus_one_ell_three_m {m : ℕ} (h : m + 1 = 3) : m = 2 := by omega

theorem wronskian_genus_one_ell_three_int :
    (r 1 2 : ℤ) * (3 : ℤ) + (c 1 2 : ℤ) * (2 * (1 : ℤ) - 2) = (3 : ℤ) ^ 2 := by
  rw [r_one_two, c_one_two] <;> norm_num

theorem wronskian_genus_one_ell_three_rat :
    (r 1 2 : ℚ) * (3 : ℚ) + (c 1 2 : ℚ) * (2 * (1 : ℚ) - 2) = (3 : ℚ) ^ 2 := by
  rw [r_one_two, c_one_two] <;> norm_num

/-- Descending factorial `∏_{k < i} (x - k)` over a commutative ring. -/
def descFact {K : Type*} [CommRing K] (x : K) (i : ℕ) : K :=
  ∏ k ∈ Finset.range i, (x - (k : K))

theorem descPochhammer_eval_eq_descFact {K : Type*} [CommRing K] (x : K) (i : ℕ) :
    (_root_.descPochhammer K i).eval x = descFact x i := by
  unfold descFact
  exact _root_.descPochhammer_eval_eq_prod_range i x

/-- The unscaled falling-factorial Wronskian matrix `(descFact (v j) i)_{i,j}` (row `i`, column `j`). -/
def descMat {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => descFact (v j) (i : ℕ)

/-- The binomial Wronskian matrix `(binom(a j, i))_{i,j}` over a field `K`. -/
def binomMat {K : Type*} [Field K] {n : ℕ} (a : Fin n → ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => ((a j).choose (i : ℕ) : K)

/-- Determinant of `descMat v` equals the Vandermonde determinant of `v`. -/
theorem det_descMat {K : Type*} [Field K] {n : ℕ} (v : Fin n → K) :
    (descMat v).det = (Matrix.vandermonde v).det := by
  have hdeg : ∀ i : Fin n, (_root_.descPochhammer K (i : ℕ)).natDegree = (i : ℕ) :=
    fun i => _root_.descPochhammer_natDegree (R := K) (n := (i : ℕ))
  have hmonic : ∀ i : Fin n, Polynomial.Monic (_root_.descPochhammer K (i : ℕ)) :=
    fun i => _root_.monic_descPochhammer (R := K) (n := (i : ℕ))
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
    (fun j : Fin n => _root_.descPochhammer K (j : ℕ)) hdeg hmonic
  have hT : Matrix.of (fun i j : Fin n => (_root_.descPochhammer K (j : ℕ)).eval (v i)) =
      Matrix.transpose (descMat v) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, descMat,
      descPochhammer_eval_eq_descFact]
  calc
    (descMat v).det =
        (Matrix.of (fun i j : Fin n => (_root_.descPochhammer K (j : ℕ)).eval (v i))).det := by
      rw [hT, Matrix.det_transpose]
    _ = (Matrix.vandermonde v).det := h.symm

/-- Unscaled falling-factorial matrix has nonzero determinant for pairwise distinct points. -/
theorem det_descMat_ne_zero_of_injective {K : Type*} [Field K] {n : ℕ} {v : Fin n → K}
    (hv : Function.Injective v) : (descMat v).det ≠ 0 := by
  rw [det_descMat, Matrix.det_vandermonde_ne_zero_iff]
  exact hv

theorem injective_cast_strictMono {K : Type*} [Field K] [CharZero K] {n : ℕ} {a : Fin n → ℕ}
    (ha : StrictMono a) : Function.Injective (fun j : Fin n => ((a j : ℕ) : K)) := by
  intro i j hij
  apply ha.injective
  have h : ((a i : ℕ) : K) = ((a j : ℕ) : K) := hij
  exact Nat.cast_inj.mp h

theorem det_descMat_ne_zero_of_strictMono {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {a : Fin n → ℕ} (ha : StrictMono a) :
    (descMat (fun j : Fin n => ((a j : ℕ) : K))).det ≠ 0 :=
  det_descMat_ne_zero_of_injective (injective_cast_strictMono ha)

/-- Row scaling relating the binomial matrix to `descMat`: entries satisfy `descFact = i! * binom`. -/
theorem binomMat_eq_rowScale_descMat {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (a : Fin n → ℕ) :
    binomMat (K := K) a =
      Matrix.of (fun i j : Fin n =>
        (((i : ℕ).factorial : K)⁻¹) * descMat (fun j : Fin n => ((a j : ℕ) : K)) i j) := by
  ext i j
  simp only [binomMat, descMat, Matrix.of_apply]
  have h := _root_.Nat.cast_choose_eq_descPochhammer_div K (a j) (i : ℕ)
  rw [descPochhammer_eval_eq_descFact] at h
  rw [h, div_eq_mul_inv]
  exact mul_comm _ _

/-- Determinant identity `det (binom(a_j, i)) = (∏ i!⁻¹) * det Vandermonde` (paper lines 6817–6820). -/
theorem det_binomMat_eq_prod_inv_fact_mul_vandermonde {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (a : Fin n → ℕ) :
    (binomMat (K := K) a).det =
      (∏ i : Fin n, (((i : ℕ).factorial : K)⁻¹)) *
        (Matrix.vandermonde (fun j : Fin n => ((a j : ℕ) : K))).det := by
  rw [binomMat_eq_rowScale_descMat, Matrix.det_mul_column, det_descMat]

/-- Explicit Vandermonde product form over all pairs `i < j` in `Fin n` (`j ∈ Finset.Ioi i`). -/
theorem det_binomMat_eq_vandermonde_prod {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (a : Fin n → ℕ) :
    (binomMat (K := K) a).det =
      (∏ i : Fin n, (((i : ℕ).factorial : K)⁻¹)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (((a j : ℕ) : K) - ((a i : ℕ) : K))) := by
  rw [det_binomMat_eq_prod_inv_fact_mul_vandermonde, Matrix.det_vandermonde]

/-- Quotient form `det (binom(a_j, i)) = (∏_{i<j} (a_j - a_i)) / (∏_i i!)` (lines 6817–6820). -/
theorem det_binomMat_eq_prod_div_vandermonde {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (a : Fin n → ℕ) :
    (binomMat (K := K) a).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (((a j : ℕ) : K) - ((a i : ℕ) : K))) /
        (∏ i : Fin n, (((i : ℕ).factorial : K))) := by
  rw [det_binomMat_eq_vandermonde_prod]
  simp only [Finset.prod_inv_distrib, div_eq_mul_inv]
  exact mul_comm _ _

theorem prod_inv_factorial_ne_zero {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (∏ i : Fin n, (((i : ℕ).factorial : K)⁻¹)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i : ℕ)))

/-- Characteristic-zero Wronskian nonvanishing for `det (binom(a_j, i))` when `a` is strictly increasing
(paper lines 6815–6834). -/
theorem det_binomMat_ne_zero_of_strictMono {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {a : Fin n → ℕ} (ha : StrictMono a) : (binomMat (K := K) a).det ≠ 0 := by
  rw [det_binomMat_eq_prod_inv_fact_mul_vandermonde]
  have hP := prod_inv_factorial_ne_zero (K := K) n
  have hV : (Matrix.vandermonde (fun j : Fin n => ((a j : ℕ) : K))).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact injective_cast_strictMono ha
  exact mul_ne_zero hP hV

/-- Row scaling `scaleRows d M = diagonal d * M`. -/
def scaleRows {K : Type*} [CommRing K] {n : ℕ} (d : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal d * M

theorem scaleRows_apply {K : Type*} [CommRing K] {n : ℕ} (d : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    scaleRows d M i j = d i * M i j := by
  simp [scaleRows]

theorem det_scaleRows {K : Type*} [CommRing K] {n : ℕ} (d : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) :
    (scaleRows d M).det = (∏ i : Fin n, d i) * M.det := by
  unfold scaleRows
  rw [Matrix.det_mul, Matrix.det_diagonal]

/-- Scaling rows by nonzero factors preserves determinant nonvanishing. -/
theorem det_scaleRows_ne_zero_iff {K : Type*} [Field K] {n : ℕ} (d : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (hd : ∀ i, d i ≠ 0) :
    (scaleRows d M).det ≠ 0 ↔ M.det ≠ 0 := by
  have hp : (∏ i : Fin n, d i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact hd i
  constructor
  · intro hM h0
    apply hM
    rw [det_scaleRows, h0, mul_zero]
  · intro hM
    rw [det_scaleRows]
    exact mul_ne_zero hp hM

/-- Factorial row scaling specialized to `d i = (i!)⁻¹`. -/
theorem det_invFact_scaleRows_ne_zero_iff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    (scaleRows (fun i : Fin n => (((i : ℕ).factorial : K)⁻¹)) M).det ≠ 0 ↔ M.det ≠ 0 := by
  apply det_scaleRows_ne_zero_iff
  intro i
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i : ℕ)))

/-- Classical Wronskian matrix `(d^i f_j / dz^i)(z)` (paper lines 6839–6840). -/
noncomputable def wronskianMat {K : Type*} [CommRing K] {n : ℕ} (f : Fin n → Polynomial K) (z : K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => ((Polynomial.derivative^[i.val]) (f j)).eval z

/-- Jet evaluation matrix `(1/i!) (d^i f_j / dz^i)` (paper lines 6794–6804). -/
noncomputable def jetMat {K : Type*} [Field K] {n : ℕ} (f : Fin n → Polynomial K) (z : K) :
    Matrix (Fin n) (Fin n) K :=
  scaleRows (fun i : Fin n => (((i : ℕ).factorial : K)⁻¹)) (wronskianMat f z)

theorem jetMat_entry {K : Type*} [Field K] {n : ℕ} (f : Fin n → Polynomial K) (z : K)
    (i j : Fin n) :
    jetMat f z i j =
      (((i : ℕ).factorial : K)⁻¹) * ((Polynomial.derivative^[i.val]) (f j)).eval z := by
  simp only [jetMat, scaleRows_apply, wronskianMat, Matrix.of_apply]

/-- Iterated derivative and factorial Taylor coefficient relation `i! * coeff = (f^{(i)})(z)`. -/
theorem factorial_mul_taylor_coeff {K : Type*} [Field K] (f : Polynomial K) (z : K) (i : ℕ) :
    (i.factorial : K) * (Polynomial.taylor z f).coeff i =
      ((Polynomial.derivative^[i]) f).eval z := by
  rw [Polynomial.taylor_coeff]
  have hfun := congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) i) f
  simp only [LinearMap.smul_apply] at hfun
  have h2 := congrArg (fun p : Polynomial K => Polynomial.eval z p) hfun
  simp only [Polynomial.eval_smul] at h2
  simp only [nsmul_eq_mul] at h2
  exact h2

/-- Taylor coefficient `(f.taylor z).coeff i = (i!)⁻¹ * (d^i f)(z)` in a field. -/
theorem taylor_coeff_eq_inv_factorial_mul_deriv {K : Type*} [Field K] [CharZero K] (f : Polynomial K) (z : K)
    (i : ℕ) :
    (Polynomial.taylor z f).coeff i =
      ((i.factorial : K)⁻¹) * ((Polynomial.derivative^[i]) f).eval z := by
  have hfact : (i.factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h := factorial_mul_taylor_coeff f z i
  rw [← h]
  exact (inv_mul_cancel_left₀ hfact _).symm

/-- Entries of the jet matrix equal the Taylor coefficients of `f_j` at `z`. -/
theorem jetMat_entry_eq_taylor_coeff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (f : Fin n → Polynomial K) (z : K) (i j : Fin n) :
    jetMat f z i j = (Polynomial.taylor z (f j)).coeff (i : ℕ) := by
  rw [jetMat_entry]
  exact (taylor_coeff_eq_inv_factorial_mul_deriv (f j) z (i : ℕ)).symm

/-- Jet evaluation determinant is nonzero iff classical Wronskian determinant is nonzero
(paper lines 6837–6843, characteristic zero). -/
theorem det_jetMat_ne_zero_iff_det_wronskianMat {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (f : Fin n → Polynomial K) (z : K) :
    (jetMat f z).det ≠ 0 ↔ (wronskianMat f z).det ≠ 0 := by
  unfold jetMat
  exact det_invFact_scaleRows_ne_zero_iff (wronskianMat f z)

end JetNumerics
end Papers.arxiv_2612_25799
