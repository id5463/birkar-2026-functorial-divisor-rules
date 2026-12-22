module
public import Mathlib
public import Papers.arxiv_2612_25799.Basic

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace TargetCore

/-- Numerical data `Ξ = (d, Φ_c, Γ, σ)` (paper lines 734–738 and 948–950).
`d ∈ ℤ_{>0}`, `c ∈ ℚ_{≥0}`, finite `Γ ⊂ ℚ_{>0}`, `σ ∈ ℚ[t]` with `deg σ ≤ d` (line 771). -/
structure NumericalData where
  d : ℕ
  hd : 0 < d
  c : ℚ
  hc : 0 ≤ c
  Gamma : Finset ℚ
  hGamma_pos : ∀ v ∈ Gamma, 0 < v
  sigma : Polynomial ℚ
  hsigma_deg : sigma.natDegree ≤ d

/-- Target numerical data `Ξ' = (d, Φ_{c'}, Γ', σ')` (paper lines 1018–1024).
Here `c ∈ ℚ_{≥0}` is the source coefficient parameter, `c' = cp ∈ ℚ_{>0}` is the target one,
and `c / c' ∈ ℤ_{≥0}`. -/
structure TargetNumericalData where
  d : ℕ
  hd : 0 < d
  c : ℚ
  hc : 0 ≤ c
  cp : ℚ
  hcp : 0 < cp
  hratio : ∃ n : ℤ, 0 ≤ n ∧ c / cp = (n : ℚ)
  Gamma' : Finset ℚ
  hGamma_pos' : ∀ v ∈ Gamma', 0 < v
  sigma' : Polynomial ℚ

/-- Degree bound `deg(v · t^d) ≤ d` (line 771). -/
theorem targetPoly_natDegree_le (d : ℕ) (v : ℚ) : (targetPoly d v).natDegree ≤ d := by
  unfold targetPoly
  exact Polynomial.natDegree_C_mul_X_pow_le v d

/-- Exact degree `deg(v · t^d) = d` when `v ≠ 0`. -/
theorem targetPoly_natDegree_eq (d : ℕ) {v : ℚ} (hv : v ≠ 0) :
    (targetPoly d v).natDegree = d := by
  unfold targetPoly
  exact Polynomial.natDegree_C_mul_X_pow d v hv

/-- `c ∈ Φ_c` for every `c`. -/
theorem mem_coeffSet_self (c : ℚ) : c ∈ coeffSet c :=
  ⟨1, by simp⟩

/-- Every element of `Φ_c = coeffSet c` is nonnegative when `c ≥ 0`. -/
theorem zero_le_of_mem_coeffSet {c q : ℚ} (hc : 0 ≤ c) (hq : q ∈ coeffSet c) : 0 ≤ q := by
  rcases hq with ⟨n, hn⟩
  rw [hn]
  exact mul_nonneg (by positivity) hc

/-- Additive closure of `Φ_c`, restated as an interface lemma. -/
theorem coeffSet_add_mem {c x y : ℚ} (hx : x ∈ coeffSet c) (hy : y ∈ coeffSet c) :
    x + y ∈ coeffSet c :=
  add_mem_coeffSet hx hy

/-- If `c = m · cp` for a natural number `m`, then `Φ_c ⊆ Φ_{cp}` as sets of rationals. -/
theorem coeffSet_subset_of_nat_mul {c cp : ℚ} {m : ℕ} (hcm : c = (m : ℚ) * cp) :
    coeffSet c ⊆ coeffSet cp := by
  intro q hq
  rcases hq with ⟨k, hk⟩
  refine ⟨k * m, ?_⟩
  rw [hk, hcm]
  push_cast
  ring

/-- Core equivalence (line 1023): for `c' = cp > 0`, `c / c' ∈ ℤ_{≥0}` if and only if
`c ∈ Φ_{c'} = coeffSet cp`. -/
theorem div_int_iff_mem_coeffSet {c cp : ℚ} (hcp : 0 < cp) :
    (∃ n : ℤ, 0 ≤ n ∧ c / cp = (n : ℚ)) ↔ c ∈ coeffSet cp := by
  have hcp0 : cp ≠ 0 := ne_of_gt hcp
  constructor
  · rintro ⟨n, hn0, hn⟩
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    push_cast at hn
    exact ⟨m, (div_eq_iff hcp0).mp hn⟩
  · intro hc
    rcases hc with ⟨m, hm⟩
    refine ⟨(m : ℤ), by omega, ?_⟩
    have hgoal : c / cp = (m : ℚ) := by
      rw [hm]
      exact (div_eq_iff hcp0).mpr (by ring)
    push_cast
    exact hgoal

/-- Target data satisfies `Φ_c ⊆ Φ_{c'}` (needed for retaining source boundaries in `Φ_{c'}`). -/
theorem TargetNumericalData.coeffSet_subset (Ξ' : TargetNumericalData) :
    coeffSet Ξ'.c ⊆ coeffSet Ξ'.cp := by
  have hc_mem : Ξ'.c ∈ coeffSet Ξ'.cp := (div_int_iff_mem_coeffSet Ξ'.hcp).mp Ξ'.hratio
  rcases hc_mem with ⟨m, hm⟩
  exact coeffSet_subset_of_nat_mul hm

/-- General pure-algebra satisfiability condition for `TargetNumericalData`. -/
theorem nonempty_targetNumericalData_of_ratio (d : ℕ) (hd : 0 < d) (c cp : ℚ)
    (hc : 0 ≤ c) (hcp : 0 < cp) (hr : ∃ n : ℤ, 0 ≤ n ∧ c / cp = (n : ℚ))
    (Γ : Finset ℚ) (hΓ : ∀ v ∈ Γ, 0 < v) (σ : Polynomial ℚ) :
    Nonempty TargetNumericalData :=
  ⟨{ d := d, hd := hd, c := c, hc := hc, cp := cp, hcp := hcp, hratio := hr,
     Gamma' := Γ, hGamma_pos' := hΓ, sigma' := σ }⟩

/-- A small positive singleton `{1}` of rationals. -/
noncomputable def unitGamma : Finset ℚ := {1}

theorem unitGamma_pos : ∀ v ∈ unitGamma, 0 < v := by
  intro v hv
  have hv1 : v = (1 : ℚ) := Finset.mem_singleton.mp hv
  rw [hv1]
  norm_num

/-- Source numerical data with `c = 2`, `d = 1`, `Γ = {1}`, `σ(t) = t`. -/
noncomputable def sourceDataTwo : NumericalData where
  d := 1
  hd := by norm_num
  c := 2
  hc := by norm_num
  Gamma := unitGamma
  hGamma_pos := unitGamma_pos
  sigma := targetPoly 1 1
  hsigma_deg := targetPoly_natDegree_le 1 1

/-- Source numerical data with zero boundary parameter `c = 0`. -/
noncomputable def sourceDataZeroC : NumericalData where
  d := 1
  hd := by norm_num
  c := 0
  hc := le_rfl
  Gamma := unitGamma
  hGamma_pos := unitGamma_pos
  sigma := targetPoly 1 1
  hsigma_deg := targetPoly_natDegree_le 1 1

/-- Non-empty target data with `c = 0`, `c' = 1` (ratio `0`). -/
noncomputable def targetDataZeroOverOne : TargetNumericalData where
  d := 1
  hd := by norm_num
  c := 0
  hc := le_rfl
  cp := 1
  hcp := by norm_num
  hratio := zero_source_over_target_int 1
  Gamma' := unitGamma
  hGamma_pos' := unitGamma_pos
  sigma' := targetPoly 1 1

/-- Ratio witness `3/2 ÷ 1/4 = 6 ∈ ℤ_{≥0}`. -/
theorem ratio_three_halves_over_quarter :
    ∃ n : ℤ, 0 ≤ n ∧ (3 / 2 : ℚ) / (1 / 4 : ℚ) = (n : ℚ) := by
  refine ⟨6, by norm_num, ?_⟩
  norm_num

/-- Non-empty target data with `c = 3/2`, `c' = 1/4` (ratio `6`). -/
noncomputable def targetDataRatioSix : TargetNumericalData where
  d := 1
  hd := by norm_num
  c := 3 / 2
  hc := by norm_num
  cp := 1 / 4
  hcp := by norm_num
  hratio := ratio_three_halves_over_quarter
  Gamma' := unitGamma
  hGamma_pos' := unitGamma_pos
  sigma' := targetPoly 1 2

/-- Membership equivalence for the zero-over-one target data. -/
theorem targetDataZeroOverOne_mem_iff (q : ℚ) :
    q ∈ coeffSet targetDataZeroOverOne.cp ↔ ∃ m : ℕ, q = (m : ℚ) * 1 := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, hm⟩

/-- For `targetDataRatioSix`, `coeffSet c` is contained in `coeffSet cp` explicitly. -/
theorem targetDataRatioSix_coeffSet_subset :
    coeffSet targetDataRatioSix.c ⊆ coeffSet targetDataRatioSix.cp :=
  TargetNumericalData.coeffSet_subset targetDataRatioSix

end TargetCore
end Papers.arxiv_2612_25799
