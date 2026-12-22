module
public import Mathlib
public import Papers.arxiv_2612_25799.TargetCoreData

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace TargetCore

/-- Scaling a Calabi–Yau monomial polynomial by `r^d` inside the constant coefficient. -/
theorem targetPoly_C_scale (r : ℚ) (d : ℕ) (v : ℚ) :
    Polynomial.C (r ^ d) * targetPoly d v = targetPoly d (r ^ d * v) := by
  unfold targetPoly
  rw [Polynomial.C_mul]
  ring

/-- Pointwise scaling formula `targetPoly d (r^d · v)` evaluated at `t`. -/
theorem targetPoly_scale_eval (r : ℚ) (d : ℕ) (v t : ℚ) :
    (targetPoly d (r ^ d * v)).eval t = r ^ d * (v * t ^ d) := by
  rw [eval_targetPoly]
  ring

/-- For `σ(t) = v · t^d`, `r^d · σ(t) = (r^d · v) · t^d` (line 4325). -/
theorem CY_rpow_mul_eval (r : ℚ) (d : ℕ) (v t : ℚ) :
    r ^ d * (targetPoly d v).eval t = (r ^ d * v) * t ^ d := by
  rw [eval_targetPoly]
  ring

/-- Positivity of `targetPoly d v` on `t > 0` for `v > 0` (wraps `eval_targetPoly_pos`). -/
theorem targetPoly_eval_pos {d : ℕ} {v t : ℚ} (hv : 0 < v) (ht : 0 < t) :
    0 < (targetPoly d v).eval t :=
  eval_targetPoly_pos hv ht

/-- `Γ' = {r^e · v | v ∈ Γ, 0 ≤ e ≤ d}` (line 4082). -/
noncomputable def gammaJetPrime (r : ℚ) (d : ℕ) (Γ : Finset ℚ) : Finset ℚ :=
  (Finset.range (d + 1)).biUnion (fun e => Γ.image (fun v => r ^ e * v))

/-- Membership characterization of `gammaJetPrime` using finite-set indices. -/
theorem mem_gammaJetPrime (r : ℚ) (d : ℕ) (Γ : Finset ℚ) (q : ℚ) :
    q ∈ gammaJetPrime r d Γ ↔
      ∃ v ∈ Γ, ∃ e ∈ Finset.range (d + 1), q = r ^ e * v := by
  unfold gammaJetPrime
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hq⟩
    rw [Finset.mem_image] at hq
    rcases hq with ⟨v, hv, hqv⟩
    exact ⟨v, hv, e, he, hqv.symm⟩
  · rintro ⟨v, hv, e, he, hq⟩
    refine ⟨e, he, ?_⟩
    rw [Finset.mem_image]
    exact ⟨v, hv, hq.symm⟩

/-- Clean membership form `q ∈ Γ' ↔ ∃ v ∈ Γ, ∃ e : ℕ, 0 ≤ e ∧ e ≤ d ∧ q = r^e · v`. -/
theorem mem_gammaJetPrime_iff (r : ℚ) (d : ℕ) (Γ : Finset ℚ) (q : ℚ) :
    q ∈ gammaJetPrime r d Γ ↔
      ∃ v, v ∈ Γ ∧ ∃ e : ℕ, 0 ≤ e ∧ e ≤ d ∧ q = r ^ e * v := by
  rw [mem_gammaJetPrime]
  constructor
  · rintro ⟨v, hv, e, he, hq⟩
    rw [Finset.mem_range] at he
    exact ⟨v, hv, e, by omega, by omega, hq⟩
  · rintro ⟨v, hv, e, _he0, hed, hq⟩
    refine ⟨v, hv, e, ?_, hq⟩
    rw [Finset.mem_range]
    omega

/-- `Γ' = {r^d · v | v ∈ Γ}` (lines 4323 and 4375). -/
noncomputable def gammaCYPrime (r : ℚ) (d : ℕ) (Γ : Finset ℚ) : Finset ℚ :=
  Γ.image (fun v => r ^ d * v)

/-- Membership characterization of `gammaCYPrime`. -/
theorem mem_gammaCYPrime (r : ℚ) (d : ℕ) (Γ : Finset ℚ) (q : ℚ) :
    q ∈ gammaCYPrime r d Γ ↔ ∃ v ∈ Γ, q = r ^ d * v := by
  unfold gammaCYPrime
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, hveq⟩
    exact ⟨v, hv, hveq.symm⟩
  · rintro ⟨v, hv, hq⟩
    exact ⟨v, hv, hq.symm⟩

/-- For `r > 0`, every element of `gammaJetPrime` is strictly positive. -/
theorem gammaJetPrime_pos_of_mem {r : ℚ} (hr : 0 < r) {d : ℕ} {Γ : Finset ℚ}
    (hΓ : ∀ v ∈ Γ, 0 < v) {q : ℚ} (hq : q ∈ gammaJetPrime r d Γ) : 0 < q := by
  rcases (mem_gammaJetPrime r d Γ q).mp hq with ⟨v, hv, e, _he, hqeq⟩
  rw [hqeq]
  exact mul_pos (pow_pos hr e) (hΓ v hv)

/-- Every element of `gammaJetPrime` satisfies `0 < v` (field shape for `TargetNumericalData`). -/
theorem gammaJetPrime_all_pos {r : ℚ} (hr : 0 < r) {d : ℕ} {Γ : Finset ℚ}
    (hΓ : ∀ v ∈ Γ, 0 < v) : ∀ v ∈ gammaJetPrime r d Γ, 0 < v :=
  fun _ hq => gammaJetPrime_pos_of_mem hr hΓ hq

/-- Every element of `gammaCYPrime` is in `Set.Ioi 0`. -/
theorem gammaJetPrime_mem_Ioi {r : ℚ} (hr : 0 < r) {d : ℕ} {Γ : Finset ℚ}
    (hΓ : ∀ v ∈ Γ, 0 < v) {q : ℚ} (hq : q ∈ gammaJetPrime r d Γ) : q ∈ Set.Ioi (0 : ℚ) :=
  gammaJetPrime_pos_of_mem hr hΓ hq

/-- For `r > 0`, every element of `gammaCYPrime` is strictly positive. -/
theorem gammaCYPrime_pos_of_mem {r : ℚ} (hr : 0 < r) {d : ℕ} {Γ : Finset ℚ}
    (hΓ : ∀ v ∈ Γ, 0 < v) {q : ℚ} (hq : q ∈ gammaCYPrime r d Γ) : 0 < q := by
  rcases (mem_gammaCYPrime r d Γ q).mp hq with ⟨v, hv, hqeq⟩
  rw [hqeq]
  exact mul_pos (pow_pos hr d) (hΓ v hv)

/-- Field-shaped positivity statement for `gammaCYPrime`. -/
theorem gammaCYPrime_all_pos {r : ℚ} (hr : 0 < r) {d : ℕ} {Γ : Finset ℚ}
    (hΓ : ∀ v ∈ Γ, 0 < v) : ∀ v ∈ gammaCYPrime r d Γ, 0 < v :=
  fun _ hq => gammaCYPrime_pos_of_mem hr hΓ hq

/-- `σ'(t) = r^d σ(t)` as a polynomial in `Q[t]`. -/
noncomputable def sigmaCYPrime (r : ℚ) (d : ℕ) (σ : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.C (r ^ d) * σ

/-- Evaluation of `sigmaCYPrime` gives `r^d · σ(t)`. -/
theorem eval_sigmaCYPrime (r : ℚ) (d : ℕ) (σ : Polynomial ℚ) (t : ℚ) :
    (sigmaCYPrime r d σ).eval t = r ^ d * σ.eval t := by
  unfold sigmaCYPrime
  rw [Polynomial.eval_mul, Polynomial.eval_C]

/-- For CY source `σ = targetPoly d v`, `sigmaCYPrime r d σ = targetPoly d (r^d · v)`. -/
theorem sigmaCYPrime_targetPoly (r : ℚ) (d : ℕ) (v : ℚ) :
    sigmaCYPrime r d (targetPoly d v) = targetPoly d (r ^ d * v) :=
  targetPoly_C_scale r d v

/-- Jet binomial coefficient `r_{d,m} = C(d+m, d)` (line 364), cast to `ℚ`. -/
noncomputable def rJet (d m : ℕ) : ℚ := ((d + m).choose d : ℚ)

/-- Jet binomial coefficient `c_{d,m} = C(d+m, d+1)` (line 365), cast to `ℚ`. -/
noncomputable def cJet (d m : ℕ) : ℚ := ((d + m).choose (d + 1) : ℚ)

theorem rJet_pos (d m : ℕ) : 0 < rJet d m := by
  unfold rJet
  have h : 0 < (d + m).choose d := Nat.choose_pos (Nat.le_add_right d m)
  exact_mod_cast h

theorem cJet_nonneg (d m : ℕ) : 0 ≤ cJet d m := by
  unfold cJet
  positivity

/-- For `t ≥ 0` the jet denominator `1 + c_{d,m} t` is strictly positive (hence nonzero). -/
theorem jet_denom_pos (d m : ℕ) {t : ℚ} (ht : 0 ≤ t) : 0 < 1 + cJet d m * t := by
  have hc : 0 ≤ cJet d m := cJet_nonneg d m
  have hmul : 0 ≤ cJet d m * t := mul_nonneg hc ht
  linarith

theorem jet_denom_ne_zero (d m : ℕ) {t : ℚ} (ht : 0 ≤ t) : 1 + cJet d m * t ≠ 0 :=
  ne_of_gt (jet_denom_pos d m ht)

/-- Pointwise evaluation of `(1 + c t)^d σ(r t / (1 + c t))` (lines 403–404, 4084–4085).
The outer exponent is the dimension parameter `d`, independent of `σ.natDegree`. -/
noncomputable def jetSigmaPolyAt (d : ℕ) (σ : Polynomial ℚ) (r c t : ℚ) : ℚ :=
  (1 + c * t) ^ d * σ.eval (r * t / (1 + c * t))

/-- Definitional equation of `jetSigmaPolyAt`. -/
theorem jetSigmaPolyAt_eq (d : ℕ) (σ : Polynomial ℚ) (r c t : ℚ) :
    jetSigmaPolyAt d σ r c t = (1 + c * t) ^ d * σ.eval (r * t / (1 + c * t)) :=
  rfl

/-- When `c = 0`, the jet formula degenerates to `σ(r · t)`. -/
theorem jetSigmaPolyAt_c_zero (d : ℕ) (σ : Polynomial ℚ) (r t : ℚ) :
    jetSigmaPolyAt d σ r 0 t = σ.eval (r * t) := by
  simp [jetSigmaPolyAt]

/-- At `t = 0` the jet formula always evaluates `σ` at `0`. -/
theorem jetSigmaPolyAt_t_zero (d : ℕ) (σ : Polynomial ℚ) (r c : ℚ) :
    jetSigmaPolyAt d σ r c 0 = σ.eval 0 := by
  simp [jetSigmaPolyAt]

/-- CY specialisation (lines 4377–4383): for `σ(t) = v t^d` and `1 + c t ≠ 0`,
`(1 + c t)^d σ(r t / (1 + c t)) = (r^d · v) · t^d`. -/
theorem jetSigmaPolyAt_targetPoly {d : ℕ} {v r c t : ℚ} (hne : 1 + c * t ≠ 0) :
    jetSigmaPolyAt d (targetPoly d v) r c t = (r ^ d * v) * t ^ d := by
  unfold jetSigmaPolyAt
  rw [eval_targetPoly]
  have hpow : (r * t / (1 + c * t)) ^ d = (r ^ d * t ^ d) / ((1 + c * t) ^ d) := by
    rw [div_pow, mul_pow]
  rw [hpow]
  have hpow_ne : (1 + c * t) ^ d ≠ 0 := pow_ne_zero d hne
  field_simp [hne, hpow_ne]

/-- Left-to-right form of line 4381–4383 for CY `σ`:
`(1 + c t)^d σ(r t / (1 + c t)) = r^d · σ(t)`. -/
theorem jetSigmaPolyAt_targetPoly_eq_rpow_mul {d : ℕ} {v r c t : ℚ} (hne : 1 + c * t ≠ 0) :
    jetSigmaPolyAt d (targetPoly d v) r c t = r ^ d * (targetPoly d v).eval t := by
  rw [jetSigmaPolyAt_targetPoly hne, eval_targetPoly]
  ring

/-- Jet formula with `r_{d,m}` and `c_{d,m}` on CY `σ`, for arbitrary denominator-nonzero `t`. -/
theorem jetSigmaPolyAt_jet_targetPoly {d m : ℕ} {v t : ℚ}
    (hne : 1 + cJet d m * t ≠ 0) :
    jetSigmaPolyAt d (targetPoly d v) (rJet d m) (cJet d m) t =
      (rJet d m ^ d * v) * t ^ d :=
  jetSigmaPolyAt_targetPoly hne

/-- Jet formula with `r_{d,m}` and `c_{d,m}` on CY `σ` for `t ≥ 0`, where denominator positivity
is proved automatically. -/
theorem jetSigmaPolyAt_jet_targetPoly_of_nonneg {d m : ℕ} {v t : ℚ} (ht : 0 ≤ t) :
    jetSigmaPolyAt d (targetPoly d v) (rJet d m) (cJet d m) t =
      (rJet d m ^ d * v) * t ^ d :=
  jetSigmaPolyAt_targetPoly (jet_denom_ne_zero d m ht)

/-- Line 4381–4383 with `c_{d,m}` and `r_{d,m}`: `σ' = r_{d,m}^d σ` for CY `σ`. -/
theorem jetSigmaPolyAt_jet_targetPoly_eq_rpow_mul {d m : ℕ} {v t : ℚ}
    (hne : 1 + cJet d m * t ≠ 0) :
    jetSigmaPolyAt d (targetPoly d v) (rJet d m) (cJet d m) t =
      rJet d m ^ d * (targetPoly d v).eval t :=
  jetSigmaPolyAt_targetPoly_eq_rpow_mul hne

/-- Full chain `σ'(t) = (1 + c t)^d σ(r t/(1 + c t)) = r^d · σ(t) = r^d v t^d` for CY `σ`. -/
theorem cy_jet_sigma_full_chain {d : ℕ} {v r c t : ℚ} (hne : 1 + c * t ≠ 0) :
    jetSigmaPolyAt d (targetPoly d v) r c t = r ^ d * (targetPoly d v).eval t ∧
      r ^ d * (targetPoly d v).eval t = (r ^ d * v) * t ^ d :=
  ⟨jetSigmaPolyAt_targetPoly_eq_rpow_mul hne, CY_rpow_mul_eval r d v t⟩

/-- Construct CY target numerical data with `Γ' = gammaCYPrime r d Γ`
and `σ' = r^d σ` (lines 4319–4325). -/
noncomputable def targetDataOfCY (Ξ : NumericalData) (cp r : ℚ) (hcp : 0 < cp)
    (hratio : ∃ n : ℤ, 0 ≤ n ∧ Ξ.c / cp = (n : ℚ)) (hr : 0 < r) : TargetNumericalData where
  d := Ξ.d
  hd := Ξ.hd
  c := Ξ.c
  hc := Ξ.hc
  cp := cp
  hcp := hcp
  hratio := hratio
  Gamma' := gammaCYPrime r Ξ.d Ξ.Gamma
  hGamma_pos' := gammaCYPrime_all_pos hr Ξ.hGamma_pos
  sigma' := sigmaCYPrime r Ξ.d Ξ.sigma

theorem targetDataOfCY_gamma_iff (Ξ : NumericalData) (cp r : ℚ) (hcp : 0 < cp)
    (hratio : ∃ n : ℤ, 0 ≤ n ∧ Ξ.c / cp = (n : ℚ)) (hr : 0 < r) (q : ℚ) :
    q ∈ (targetDataOfCY Ξ cp r hcp hratio hr).Gamma' ↔
      ∃ v ∈ Ξ.Gamma, q = r ^ Ξ.d * v :=
  mem_gammaCYPrime r Ξ.d Ξ.Gamma q

theorem targetDataOfCY_sigma_eval (Ξ : NumericalData) (cp r t : ℚ) (hcp : 0 < cp)
    (hratio : ∃ n : ℤ, 0 ≤ n ∧ Ξ.c / cp = (n : ℚ)) (hr : 0 < r) :
    (targetDataOfCY Ξ cp r hcp hratio hr).sigma'.eval t = r ^ Ξ.d * Ξ.sigma.eval t :=
  eval_sigmaCYPrime r Ξ.d Ξ.sigma t

/-- Construct target data with the general jet `Γ' = {r_{d,m}^e v | v ∈ Γ, 0 ≤ e ≤ d}` (line 4082)
and a given target polynomial `σ'`. -/
noncomputable def targetDataWithJetGamma (Ξ : NumericalData) (cp : ℚ) (hcp : 0 < cp)
    (hratio : ∃ n : ℤ, 0 ≤ n ∧ Ξ.c / cp = (n : ℚ)) (m : ℕ) (σ' : Polynomial ℚ) :
    TargetNumericalData where
  d := Ξ.d
  hd := Ξ.hd
  c := Ξ.c
  hc := Ξ.hc
  cp := cp
  hcp := hcp
  hratio := hratio
  Gamma' := gammaJetPrime (rJet Ξ.d m) Ξ.d Ξ.Gamma
  hGamma_pos' := gammaJetPrime_all_pos (rJet_pos Ξ.d m) Ξ.hGamma_pos
  sigma' := σ'

theorem targetDataWithJetGamma_gamma_iff (Ξ : NumericalData) (cp : ℚ) (hcp : 0 < cp)
    (hratio : ∃ n : ℤ, 0 ≤ n ∧ Ξ.c / cp = (n : ℚ)) (m : ℕ) (σ' : Polynomial ℚ) (q : ℚ) :
    q ∈ (targetDataWithJetGamma Ξ cp hcp hratio m σ').Gamma' ↔
      ∃ v, v ∈ Ξ.Gamma ∧ ∃ e : ℕ, 0 ≤ e ∧ e ≤ Ξ.d ∧ q = rJet Ξ.d m ^ e * v :=
  mem_gammaJetPrime_iff (rJet Ξ.d m) Ξ.d Ξ.Gamma q

/-- Ratio witness for `sourceDataTwo` (`c = 2`) over `cp = 1` (`c / c' = 2`). -/
theorem ratio_two_over_one :
    ∃ n : ℤ, 0 ≤ n ∧ sourceDataTwo.c / (1 : ℚ) = (n : ℚ) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show sourceDataTwo.c = (2 : ℚ) from rfl]
  norm_num

/-- Concrete non-empty CY-scaled target data built from `sourceDataTwo` with `r = 2`, `c' = 1`. -/
noncomputable def targetDataCYScaled : TargetNumericalData :=
  targetDataOfCY sourceDataTwo 1 2 (by norm_num) ratio_two_over_one (by norm_num)

theorem targetDataCYScaled_sigma_eval (t : ℚ) :
    targetDataCYScaled.sigma'.eval t = 2 ^ (1 : ℕ) * sourceDataTwo.sigma.eval t :=
  targetDataOfCY_sigma_eval sourceDataTwo 1 2 t (by norm_num) ratio_two_over_one (by norm_num)

/-- Concrete non-empty jet-`Γ'` target data with `m = 1`. -/
noncomputable def targetDataJetScaled : TargetNumericalData :=
  targetDataWithJetGamma sourceDataTwo 1 (by norm_num) ratio_two_over_one 1 (targetPoly 1 1)

theorem targetDataJetScaled_gamma_mem (q : ℚ) :
    q ∈ targetDataJetScaled.Gamma' ↔
      ∃ v, v ∈ sourceDataTwo.Gamma ∧ ∃ e : ℕ, 0 ≤ e ∧ e ≤ sourceDataTwo.d ∧
        q = rJet sourceDataTwo.d 1 ^ e * v :=
  targetDataWithJetGamma_gamma_iff sourceDataTwo 1 (by norm_num) ratio_two_over_one 1
    (targetPoly 1 1) q

end TargetCore
end Papers.arxiv_2612_25799
