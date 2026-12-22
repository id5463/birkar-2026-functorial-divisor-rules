module
public import Mathlib
public import Papers.arxiv_2612_25799.JetNumerics
public import Papers.arxiv_2612_25799.JetNumericsExamples

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace JetNumerics

/-- Additive Pic/divisor-class model of the `prop-relative-jet-divisors` line-bundle class:
`r_{d,m} • L + c_{d,m} • K - M`, where `•` is `L^{⊗ r}` / `ω^{⊗ c}` and `- M` is the negative
exponent `(det p^* p_* L)^{-1}` on TeX lines 2988 and 3024–3025 (`L` for `ℒ`, `K` for `ω_{X/S}`). -/
def RclassLineBundle {V : Type*} [AddCommGroup V] (d m : ℕ) (L K M : V) : V :=
  r d m • L + c d m • K - M

theorem RclassLineBundle_eq_add_neg {V : Type*} [AddCommGroup V] (d m : ℕ) (L K M : V) :
    RclassLineBundle d m L K M = r d m • L + c d m • K + (-M) := by
  unfold RclassLineBundle
  abel

theorem RclassLineBundle_eq_Rlin_sub {V : Type*} [AddCommGroup V] (d m : ℕ) (L K M : V) :
    RclassLineBundle d m L K M = Rlin d m L K - M := rfl

theorem RclassLineBundle_one_two {V : Type*} [AddCommGroup V] (L K M : V) :
    RclassLineBundle 1 2 L K M = (3 : ℕ) • L + (3 : ℕ) • K - M := by
  unfold RclassLineBundle
  rw [r_one_two, c_one_two]

/-- Additive model of `M_m = det P^m_{X/S}(L) ⊗ (det p^* p_* L)^{-1}` (TeX lines 2983–2989):
`Pdet` is the class of `det P^m`, `E` is the class of `det p^* p_* L`, and `- E` is the inverse. -/
def MLineBundleClass {V : Type*} [AddCommGroup V] (Pdet E : V) : V := Pdet - E

theorem MLineBundleClass_eq_add_neg {V : Type*} [AddCommGroup V] (Pdet E : V) :
    MLineBundleClass Pdet E = Pdet + (-E) := by
  unfold MLineBundleClass
  abel

/-- Rational `Module ℚ` version of the `prop:2968` line-bundle class linear combination. -/
def RclassLineBundleRat {V : Type*} [AddCommGroup V] [Module ℚ V] (d m : ℕ) (L K M : V) : V :=
  (r d m : ℚ) • L + (c d m : ℚ) • K - M

/-- Factoring out the `c` coefficient is valid only over `Module ℚ` with nonzero denominator `c`. -/
theorem RclassLineBundleRat_factor_c {V : Type*} [AddCommGroup V] [Module ℚ V]
    (d m : ℕ) (L K M : V) (hc : (c d m : ℚ) ≠ 0) :
    RclassLineBundleRat d m L K M =
      (r d m : ℚ) • L + (c d m : ℚ) • (K - ((1 : ℚ) / c d m) • M) := by
  have hcm : (c d m : ℚ) • (((1 : ℚ) / c d m) • M) = M := by
    rw [← mul_smul]
    have h : (c d m : ℚ) * ((1 : ℚ) / c d m) = 1 := by field_simp [hc]
    rw [h, one_smul]
  unfold RclassLineBundleRat
  rw [smul_sub, hcm]
  abel

/-- Factoring out the `r` coefficient over `Module ℚ` needs no extra hypothesis because `r_{d,m} > 0`. -/
theorem RclassLineBundleRat_factor_r {V : Type*} [AddCommGroup V] [Module ℚ V]
    (d m : ℕ) (L K M : V) :
    RclassLineBundleRat d m L K M =
      (r d m : ℚ) • (L - ((1 : ℚ) / r d m) • M) + (c d m : ℚ) • K := by
  have hr : (r d m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (r_pos d m))
  have hrm : (r d m : ℚ) • (((1 : ℚ) / r d m) • M) = M := by
    rw [← mul_smul]
    have h : (r d m : ℚ) * ((1 : ℚ) / r d m) = 1 := by field_simp [hr]
    rw [h, one_smul]
  unfold RclassLineBundleRat
  rw [smul_sub, hrm]
  abel

/-- Matrix scalar determinant over a commutative ring for `Fin n` index: `det (u • A) = u^n det A`. -/
theorem det_smul_fin {R : Type*} [CommRing R] {n : ℕ} (u : R)
    (A : Matrix (Fin n) (Fin n) R) : (u • A).det = u ^ n * A.det := by
  simpa using Matrix.det_smul A u

/-- 3×3 matrix determinant scaling `det (u • A) = u^3 det A` (cubic twist factor at rank `r_{1,2} = 3`). -/
theorem det_smul_three {R : Type*} [CommRing R] (u : R)
    (A : Matrix (Fin 3) (Fin 3) R) : (u • A).det = u ^ 3 * A.det := by
  simpa using Matrix.det_smul A u

theorem det_smul_card_three {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 3) (u : R) (A : Matrix ι ι R) : (u • A).det = u ^ 3 * A.det := by
  rw [Matrix.det_smul, hcard]

/-- Multiplying a generator by a unit power `u^k` preserves its principal ideal. -/
theorem unit_pow_span_eq {R : Type*} [CommRing R] (u : R) (hu : IsUnit u) (k : ℕ) (d : R) :
    Ideal.span {u ^ k * d} = Ideal.span {d} :=
  Ideal.span_singleton_mul_left_unit (hu.pow k) d

/-- Unit `u : Rˣ` version of principal ideal invariance under `u^k` scaling. -/
theorem units_pow_span_eq {R : Type*} [CommRing R] (u : Rˣ) (k : ℕ) (d : R) :
    Ideal.span {((u : R) ^ k * d)} = Ideal.span {d} :=
  unit_pow_span_eq (u : R) u.isUnit k d

/-- Scaling a 3×3 matrix by a unit `u` leaves its determinant principal ideal unchanged:
algebraic version of "multiplying a section by a unit does not change its divisor". -/
theorem det_three_unit_span_eq {R : Type*} [CommRing R] (u : R) (hu : IsUnit u)
    (A : Matrix (Fin 3) (Fin 3) R) :
    Ideal.span {(u • A).det} = Ideal.span {A.det} := by
  rw [det_smul_three u A]
  exact unit_pow_span_eq u hu 3 A.det

/-- General `Fin n` version of determinant principal-ideal invariance under unit scaling. -/
theorem det_fin_unit_span_eq {R : Type*} [CommRing R] {n : ℕ} (u : R) (hu : IsUnit u)
    (A : Matrix (Fin n) (Fin n) R) :
    Ideal.span {(u • A).det} = Ideal.span {A.det} := by
  rw [det_smul_fin u A]
  exact unit_pow_span_eq u hu n A.det

/-- Cube twist cancellation in the additive Pic class group: `(P + 3 • n) - (E + 3 • n) = P - E`. -/
theorem twist_three_cancel {V : Type*} [AddCommGroup V] (P E n : V) :
    (P + 3 • n) - (E + 3 • n) = P - E := by
  abel

/-- General `k`-fold twist cancellation in an additive commutative group. -/
theorem twist_k_cancel {V : Type*} [AddCommGroup V] (k : ℕ) (P E n : V) :
    (P + k • n) - (E + k • n) = P - E := by
  abel

theorem twist_three_cancel_zsmul {V : Type*} [AddCommGroup V] (P E n : V) :
    (P + (3 : ℤ) • n) - (E + (3 : ℤ) • n) = P - E := by
  abel

/-- `M_2` / `R_2` determinant difference class is unchanged when both factors acquire the same
triple base twist `3 • n` (algebraic shadow of `rem-relative-jets-base-twist`, TeX lines 3134–3164). -/
theorem MLineBundleClass_twist_three_invariant {V : Type*} [AddCommGroup V] (P E n : V) :
    MLineBundleClass (P + 3 • n) (E + 3 • n) = MLineBundleClass P E :=
  twist_three_cancel P E n

/-- `R_2` determinant difference class independent of the base twist class `n`. -/
theorem R2_class_independent_of_twist {V : Type*} [AddCommGroup V] (P E n : V) :
    MLineBundleClass (P + 3 • n) (E + 3 • n) = P - E :=
  twist_three_cancel P E n

/-- Natural-index parameter function for vanishing sequence `(0, 1, n)`. -/
def planeCubicNatSeq (n : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then 1 else n

theorem planeCubicNatSeq_zero (n : ℕ) : planeCubicNatSeq n 0 = 0 := by
  simp [planeCubicNatSeq]

theorem planeCubicNatSeq_one (n : ℕ) : planeCubicNatSeq n 1 = 1 := by
  simp [planeCubicNatSeq]

theorem planeCubicNatSeq_two (n : ℕ) : planeCubicNatSeq n 2 = n := by
  simp [planeCubicNatSeq]

/-- Sum over `Finset.range 3` of `a i - i` for `(0, 1, n)` equals `n - 2`. -/
theorem planeCubicNatSeq_range_sum (n : ℕ) :
    ∑ i ∈ Finset.range 3, (planeCubicNatSeq n i - i) = n - 2 := by
  simp [Finset.sum_range_succ, planeCubicNatSeq] <;> omega

/-- Instance of general `wronskianMultiplicity` at `m = 2` for `(0, 1, n)`. -/
theorem planeCubic_wronskianMultiplicity_nat (n : ℕ) :
    wronskianMultiplicity (planeCubicNatSeq n) 2 = n - 2 := by
  unfold wronskianMultiplicity
  exact planeCubicNatSeq_range_sum n

/-- Bundled plane-cubic `n ∈ {2, 3}` facts: `StrictMono`, `range 3` sum, general `m = 2` multiplicity,
and multiplicity value in `{0, 1}` (0 for non-flex `n = 2`, 1 for simple flex `n = 3`). -/
theorem planeCubic_vanishing_sequence_mem {n : ℕ} (hn : n ∈ ({2, 3} : Finset ℕ)) :
    StrictMono (planeCubicSeq n) ∧
      (∑ i ∈ Finset.range 3, (planeCubicNatSeq n i - i) = n - 2) ∧
      (wronskianMultiplicity (planeCubicNatSeq n) 2 = n - 2) ∧
      (n - 2 ∈ ({0, 1} : Finset ℕ)) := by
  have hn' : n = 2 ∨ n = 3 := by simpa using hn
  have hle : 2 ≤ n := by omega
  refine ⟨planeCubicSeq_strictMono hle, planeCubicNatSeq_range_sum n,
    planeCubic_wronskianMultiplicity_nat n, ?_⟩
  rcases hn' with rfl | rfl <;> decide

/-- Small-parameter `t < 1` numeric klt bound for multiplicity `mult ∈ {0, 1}`:
`0 ≤ t * mult ∧ t * mult < 1` for `0 < t < 1`. -/
theorem klt_mult_t_bound {mult : ℕ} (hm : mult ∈ ({0, 1} : Finset ℕ)) {t : ℚ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ t * (mult : ℚ) ∧ t * (mult : ℚ) < 1 := by
  have hm' : mult = 0 ∨ mult = 1 := by simpa using hm
  rcases hm' with rfl | rfl
  · norm_num
  · simp only [Nat.cast_one, mul_one]
    exact ⟨ht0.le, ht1⟩

/-- Plane-cubic small `t` bound specialized to vanishing parameter `n ∈ {2, 3}` and multiplicity `n - 2`. -/
theorem planeCubic_klt_t_bound {n : ℕ} (hn : n ∈ ({2, 3} : Finset ℕ)) {t : ℚ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ t * ((n - 2 : ℕ) : ℚ) ∧ t * ((n - 2 : ℕ) : ℚ) < 1 := by
  have hn' : n = 2 ∨ n = 3 := by simpa using hn
  refine klt_mult_t_bound ?_ ht0 ht1
  rcases hn' with rfl | rfl <;> decide

end JetNumerics
end Papers.arxiv_2612_25799
