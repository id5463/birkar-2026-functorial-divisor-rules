module
public import Mathlib
public import Papers.arxiv_2612_25799.JetNumerics
public import Papers.arxiv_2612_25799.JetNumericsWronskian

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace JetNumerics

/-- Del Pezzo surface numerical rank `r_{2,m} = binom(m + 2, 2)` (paper line 6483). -/
theorem delPezzo_r_two (m : ℕ) : r 2 m = (m + 2).choose 2 := r_two_eq m

theorem r_two_one : r 2 1 = 3 := by decide
theorem c_two_one : c 2 1 = 1 := by decide
theorem r_two_two : r 2 2 = 6 := by decide
theorem c_two_two : c 2 2 = 4 := by decide
theorem r_two_three : r 2 3 = 10 := by decide
theorem c_two_three : c 2 3 = 10 := by decide

theorem q_two_three : q 2 3 = 0 := by decide
theorem q_two_one : q 2 1 = 2 := by decide
theorem q_two_two : q 2 2 = 2 := by decide

/-- Del Pezzo numerical degree solutions with the standard degree bounds `1 ≤ e ≤ 9` and `1 ≤ m`:
`h^0(S, -K_S) = e + 1 = r_{2,m}` holds exactly for `(e, m) = (2, 1), (5, 2), (9, 3)`
(paper lines 6473–6488). -/
theorem delPezzo_rank_eq_cases {e m : ℕ} (he9 : e ≤ 9) (hm1 : 1 ≤ m)
    (h : e + 1 = r 2 m) :
    (e = 2 ∧ m = 1) ∨ (e = 5 ∧ m = 2) ∨ (e = 9 ∧ m = 3) := by
  have h1 : r 2 1 = 3 := r_two_one
  have h2 : r 2 2 = 6 := r_two_two
  have h3 : r 2 3 = 10 := r_two_three
  have h4 : r 2 4 = 15 := by decide
  have hm3 : m ≤ 3 := by
    by_contra hnot
    have hm4 : 4 ≤ m := by omega
    have hmono : r 2 4 ≤ r 2 m := by
      unfold r
      exact Nat.choose_le_choose 2 (by omega)
    omega
  interval_cases m <;> omega

theorem delPezzo_rank_eq_iff {e m : ℕ} (he1 : 1 ≤ e) (he9 : e ≤ 9) (hm1 : 1 ≤ m) :
    e + 1 = r 2 m ↔ (e = 2 ∧ m = 1) ∨ (e = 5 ∧ m = 2) ∨ (e = 9 ∧ m = 3) := by
  constructor
  · exact delPezzo_rank_eq_cases he9 hm1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem delPezzo_rank_eq_pair_cases {e m : ℕ} (he9 : e ≤ 9) (hm1 : 1 ≤ m)
    (h : e + 1 = r 2 m) :
    (e, m) = (2, 1) ∨ (e, m) = (5, 2) ∨ (e, m) = (9, 3) := by
  rcases delPezzo_rank_eq_cases he9 hm1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Degree-2 del Pezzo first jet coefficient class `3(-K) + K = -2K` (paper line 6496). -/
theorem delPezzo_deg2_R1_nsmul {V : Type*} [AddCommGroup V] (v : V) :
    (3 : ℕ) • (-v) + (1 : ℕ) • v = (2 : ℕ) • (-v) := by abel

theorem delPezzo_deg2_R1_Rlin {V : Type*} [AddCommGroup V] (v : V) :
    Rlin 2 1 (-v) v = (2 : ℕ) • (-v) := by
  unfold Rlin
  rw [r_two_one, c_two_one]
  abel

theorem delPezzo_deg2_R1_zsmul {V : Type*} [AddCommGroup V] (v : V) :
    (r 2 1 : ℤ) • (-v) + (c 2 1 : ℤ) • v = (2 : ℤ) • (-v) := by
  rw [anticanonical_zsmul, q_two_one]

/-- Degree-5 del Pezzo second jet coefficient class `6(-K) + 4K = -2K` (lines 6504, 6523). -/
theorem delPezzo_deg5_R2_nsmul {V : Type*} [AddCommGroup V] (v : V) :
    (6 : ℕ) • (-v) + (4 : ℕ) • v = (2 : ℕ) • (-v) := by abel

theorem delPezzo_deg5_R2_Rlin {V : Type*} [AddCommGroup V] (v : V) :
    Rlin 2 2 (-v) v = (2 : ℕ) • (-v) := by
  unfold Rlin
  rw [r_two_two, c_two_two]
  abel

/-- Degree-9 del Pezzo (`P^2`) third jet numerical vanishing `q_{2,3} = 0` and
`10(-K) + 10K = 0` (lines 6528–6530). -/
theorem delPezzo_deg9_R3_Rlin_zero {V : Type*} [AddCommGroup V] (v : V) :
    Rlin 2 3 (-v) v = 0 := by
  unfold Rlin
  rw [r_two_three, c_two_three]
  abel

theorem delPezzo_deg9_anticanonical_zsmul_zero {V : Type*} [AddCommGroup V] (v : V) :
    (r 2 3 : ℤ) • (-v) + (c 2 3 : ℤ) • v = (0 : ℤ) • (-v) := by
  rw [anticanonical_zsmul, q_two_three]

/-- Numerical vanishing criterion from `prop:4446` / `q_{d,m}`: `r_{d,d+1} = c_{d,d+1}` and
`q_{d,d+1} = 0` (paper lines 4446–4466, 6444–6450). -/
theorem projSpace_jet_vanishing_coeff (d : ℕ) :
    r d (d + 1) = c d (d + 1) ∧ q d (d + 1) = 0 :=
  ⟨r_eq_c_self_succ d, q_eq_zero_self_succ d⟩

theorem projSpace_jet_q_vanishing_iff (d m : ℕ) : q d m = 0 ↔ m = d + 1 :=
  q_eq_zero_iff d m

/-- Genus-one degree `ℓ^2` over `ℕ` from `m + 1 = ℓ` with `ℓ > 0` (paper line 6882). -/
theorem genus_one_degree_sq_nat {m ℓ : ℕ} (_hℓ : 1 ≤ ℓ) (h : m + 1 = ℓ) :
    (m + 1) * ℓ = ℓ ^ 2 := by
  rw [h, pow_two]

/-- Combined curve check for `d = 1`, `m = 2`, `R_2(L) = 3A + 3K_X` and degree evaluation. -/
theorem curve_R2_coeff_and_degree {V : Type*} [AddCommGroup V] (deg : V →+ ℚ) (A K : V)
    (g ℓ : ℚ) (hA : deg A = ℓ) (hK : deg K = 2 * g - 2) :
    Rlin 1 2 A K = (3 : ℕ) • A + (3 : ℕ) • K ∧
      deg (Rlin 1 2 A K) = 3 * ℓ + 3 * (2 * g - 2) := by
  refine ⟨Rlin_one_two A K, ?_⟩
  rw [deg_Rlin_rat, hA, hK, r_one_two, c_one_two]
  push_cast <;> ring

/-- Specialization `ℓ = 3`, `g = 1`, `m = 2`: `R_2 = 3A + 3K` and `deg R_2 = 9 = 3^2`. -/
theorem genus_one_ell_three_R2_degree {V : Type*} [AddCommGroup V] (deg : V →+ ℚ) (A K : V)
    (hA : deg A = 3) (hK : deg K = 2 * (1 : ℚ) - 2) :
    Rlin 1 2 A K = (3 : ℕ) • A + (3 : ℕ) • K ∧
      deg (Rlin 1 2 A K) = (3 : ℚ) ^ 2 := by
  refine ⟨Rlin_one_two A K, ?_⟩
  have h := deg_Rlin_curve_formula deg 2 A K 1 3 hA hK
  norm_num at h
  rw [h] <;> norm_num

/-- Plane-cubic vanishing sequence `(0, 1, n)` at `m = 2` (`h^0 = 3`), indexed by `Fin 3`. -/
def planeCubicSeq (n : ℕ) : Fin 3 → ℕ := ![0, 1, n]

theorem planeCubicSeq_zero (n : ℕ) : planeCubicSeq n 0 = 0 := by
  simp [planeCubicSeq]

theorem planeCubicSeq_one (n : ℕ) : planeCubicSeq n 1 = 1 := by
  simp [planeCubicSeq]

theorem planeCubicSeq_two (n : ℕ) : planeCubicSeq n 2 = n := by
  simp [planeCubicSeq]

theorem planeCubicSeq_strictMono {n : ℕ} (hn : 2 ≤ n) : StrictMono (planeCubicSeq n) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · change planeCubicSeq n 0 < planeCubicSeq n 1
    rw [planeCubicSeq_zero, planeCubicSeq_one]
    omega
  · change planeCubicSeq n 1 < planeCubicSeq n 2
    rw [planeCubicSeq_one, planeCubicSeq_two]
    omega

/-- Multiplicity `∑_{i=0}^2 (a_i - i)` for the plane-cubic sequence `(0, 1, n)` equals `n - 2`. -/
theorem planeCubic_multiplicityFin (n : ℕ) :
    wronskianMultiplicityFin (planeCubicSeq n) = n - 2 := by
  unfold wronskianMultiplicityFin
  rw [Fin.sum_univ_three]
  change (planeCubicSeq n 0 - 0) + (planeCubicSeq n 1 - 1) + (planeCubicSeq n 2 - 2) = n - 2
  rw [planeCubicSeq_zero, planeCubicSeq_one, planeCubicSeq_two]
  omega

/-- Non-flex value `(0, 1, 2)` has Wronskian multiplicity `0` (`n = 2`). -/
theorem planeCubic_multiplicity_nonflex :
    wronskianMultiplicityFin (planeCubicSeq 2) = 0 := by
  simp [planeCubic_multiplicityFin]

/-- Flex value `(0, 1, 3)` has Wronskian multiplicity `1` (`n = 3`). -/
theorem planeCubic_multiplicity_flex :
    wronskianMultiplicityFin (planeCubicSeq 3) = 1 := by
  simp [planeCubic_multiplicityFin]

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
