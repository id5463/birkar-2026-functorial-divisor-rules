module
public import Mathlib

@[expose] public section

namespace Papers.arxiv_2612_25799

/-- Coefficient monoid `Φ_c = c ℤ_{≥0}` (paper §2.3, lines 735–739). -/
noncomputable def coeffSet (c : ℚ) : Set ℚ := {q : ℚ | ∃ n : ℕ, q = n * c}

theorem zero_mem_coeffSet (c : ℚ) : (0 : ℚ) ∈ coeffSet c :=
  ⟨0, by simp⟩

theorem add_mem_coeffSet {c x y : ℚ} (hx : x ∈ coeffSet c) (hy : y ∈ coeffSet c) :
    x + y ∈ coeffSet c := by
  rcases hx with ⟨m, rfl⟩
  rcases hy with ⟨n, rfl⟩
  refine ⟨m + n, ?_⟩
  push_cast
  ring

/-- Volume polynomial `v · t^d` used for constant contractions on Calabi–Yau-type minimal models. -/
noncomputable def targetPoly (d : ℕ) (v : ℚ) : Polynomial ℚ :=
  Polynomial.C v * Polynomial.X ^ d

theorem eval_targetPoly (d : ℕ) (v t : ℚ) : (targetPoly d v).eval t = v * t ^ d := by
  simp [targetPoly]

theorem eval_targetPoly_pos {d : ℕ} {v t : ℚ} (hv : 0 < v) (ht : 0 < t) :
    0 < (targetPoly d v).eval t := by
  rw [eval_targetPoly]
  exact mul_pos hv (pow_pos ht d)

/-- For a source with `c = 0` (zero boundary), `c / c'` is the nonnegative integer `0`. -/
theorem zero_source_over_target_int (cp : ℚ) : ∃ n : ℤ, 0 ≤ n ∧ (0 : ℚ) / cp = n :=
  ⟨0, le_rfl, by simp⟩

end Papers.arxiv_2612_25799
