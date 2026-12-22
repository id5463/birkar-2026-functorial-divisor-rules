module
public import Mathlib

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace JetNumerics

/-- The jet rank coefficient `r_{d,m} = binom(d + m, d)` (paper lines 362–366). -/
def r (d m : ℕ) : ℕ := (d + m).choose d

/-- The jet correction coefficient `c_{d,m} = binom(d + m, d + 1)` (paper lines 362–366). -/
def c (d m : ℕ) : ℕ := (d + m).choose (d + 1)

/-- The anticanonical coefficient `q_{d,m} = r_{d,m} - c_{d,m}` (paper lines 6437–6442). -/
def q (d m : ℕ) : ℤ := (r d m : ℤ) - (c d m : ℤ)

theorem r_pos (d m : ℕ) : 0 < r d m := by
  unfold r
  exact Nat.choose_pos (by omega)

theorem r_eq_choose_right (d m : ℕ) : r d m = (d + m).choose m := by
  unfold r
  exact Nat.choose_symm_add

theorem c_eq_choose_pred {d m : ℕ} (hm : 1 ≤ m) : c d m = (d + m).choose (m - 1) := by
  unfold c
  have hk : d + 1 ≤ d + m := by omega
  have h := Nat.choose_symm (n := d + m) (k := d + 1) hk
  have hs : d + m - (d + 1) = m - 1 := by omega
  rw [hs] at h
  exact h.symm

/-- Pascal identity `r_{d,m} + c_{d,m} = c_{d,m+1}`. -/
theorem r_add_c_eq_c_succ (d m : ℕ) : r d m + c d m = c d (m + 1) := by
  have hidx : d + (m + 1) = (d + m) + 1 := by omega
  have h := Nat.choose_succ_succ' (d + m) d
  unfold r c
  rw [hidx]
  exact h.symm

theorem pascal_choose (d m : ℕ) :
    (d + m).choose d + (d + m).choose (d + 1) = (d + m + 1).choose (d + 1) :=
  (Nat.choose_succ_succ' (d + m) d).symm

/-- Symmetry form `c_{d,m+1} = binom(d + m + 1, m)`. -/
theorem c_succ_eq_choose_right (d m : ℕ) : c d (m + 1) = (d + m + 1).choose m := by
  have h1 : d + (m + 1) = (d + 1) + m := by omega
  have h2 : d + m + 1 = (d + 1) + m := by omega
  unfold c
  rw [h1, h2]
  exact Nat.choose_symm_add

/-- The identity `m * r_{d,m} = (d + 1) * c_{d,m}` used at paper line 4904. -/
theorem mul_r_eq (d m : ℕ) : m * r d m = (d + 1) * c d m := by
  have h := Nat.choose_succ_right_eq (d + m) d
  have hsub : d + m - d = m := by omega
  rw [hsub] at h
  calc
    m * r d m = r d m * m := Nat.mul_comm _ _
    _ = c d m * (d + 1) := h.symm
    _ = (d + 1) * c d m := Nat.mul_comm _ _

theorem r_d_zero (d : ℕ) : r d 0 = 1 := by
  unfold r
  rw [Nat.add_zero, Nat.choose_self]

theorem c_d_zero (d : ℕ) : c d 0 = 0 := by
  unfold c
  rw [Nat.add_zero, Nat.choose_eq_zero_of_lt (show d < d + 1 by omega)]

theorem q_d_zero (d : ℕ) : q d 0 = 1 := by
  simp [q, r_d_zero, c_d_zero]

/-- Hockey-stick sum `sum_{i=0}^{m-1} binom(d + i, d) = c_{d,m}` (paper line 4734). -/
theorem sum_range_choose_eq_choose (d m : ℕ) :
    ∑ i ∈ Finset.range m, (d + i).choose d = (d + m).choose (d + 1) := by
  induction m with
  | zero =>
      rw [Finset.range_zero, Finset.sum_empty,
        Nat.choose_eq_zero_of_lt (show d + 0 < d + 1 by omega)]
  | succ m ih =>
      have hidx : d + (m + 1) = (d + m) + 1 := by omega
      rw [Finset.sum_range_succ, ih, hidx, Nat.choose_succ_succ' (d + m) d]
      exact Nat.add_comm _ _

theorem sum_range_choose_eq_c (d m : ℕ) :
    ∑ i ∈ Finset.range m, (d + i).choose d = c d m :=
  sum_range_choose_eq_choose d m

/-- One-based hockey-stick form `∑_{i=1}^m binom(d + (i - 1), d) = c_{d,m}` (line 4734). -/
theorem sum_Icc_one_sub_choose_eq_c (d m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (d + (i - 1)).choose d = c d m := by
  induction m with
  | zero =>
      have h0 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
      rw [h0, Finset.sum_empty, c_d_zero]
  | succ m ih =>
      rw [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega)
        (fun i => (d + (i - 1)).choose d), ih]
      change c d m + (d + ((m + 1) - 1)).choose d = c d (m + 1)
      have hs : m + 1 - 1 = m := by omega
      rw [hs, Nat.add_comm (c d m) ((d + m).choose d)]
      exact r_add_c_eq_c_succ d m

/-- Literal paper form `∑_{i=1}^m binom(d + i - 1, d) = c_{d,m}` at line 4734. -/
theorem sum_Icc_one_paper_form (d m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (d + i - 1).choose d = c d m := by
  rw [← sum_Icc_one_sub_choose_eq_c d m]
  apply Finset.sum_congr rfl
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have harg : d + i - 1 = d + (i - 1) := by omega
  rw [harg]

theorem r_one (m : ℕ) : r 1 m = m + 1 := by
  unfold r
  rw [Nat.add_comm 1 m, Nat.choose_one_right]

theorem r_two_eq (m : ℕ) : r 2 m = (m + 2).choose 2 := by
  unfold r
  rw [Nat.add_comm 2 m]

theorem c_one_eq_choose_two (m : ℕ) : c 1 m = (m + 1).choose 2 := by
  have h1 : 1 + m = m + 1 := by omega
  have h2 : 1 + 1 = 2 := by omega
  unfold c
  rw [h1, h2]

theorem two_mul_c_one (m : ℕ) : 2 * c 1 m = m * (m + 1) := by
  have h := mul_r_eq 1 m
  rw [r_one] at h
  have h2 : 1 + 1 = (2 : ℕ) := by omega
  rw [h2] at h
  exact h.symm

theorem c_one_eq_div (m : ℕ) : c 1 m = m * (m + 1) / 2 := by
  have h := two_mul_c_one m
  omega

@[simp] theorem r_one_one : r 1 1 = 2 := by decide
@[simp] theorem c_one_one : c 1 1 = 1 := by decide
@[simp] theorem r_one_two : r 1 2 = 3 := by decide
@[simp] theorem c_one_two : c 1 2 = 3 := by decide

theorem q_cast_rat (d m : ℕ) : (q d m : ℚ) = (r d m : ℚ) - (c d m : ℚ) := by
  unfold q
  push_cast <;> ring

/-- Product form `(d + 1) * q_{d,m} = (d + 1 - m) * r_{d,m}` in `ℤ`, free of division. -/
theorem mul_q_eq (d m : ℕ) :
    ((d : ℤ) + 1) * q d m = ((d : ℤ) + 1 - (m : ℤ)) * (r d m : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (mul_r_eq d m)
  push_cast at h
  unfold q
  linear_combination h

/-- The closed form `q_{d,m} = ((d + 1 - m) / (d + 1)) * binom(d + m, d)` over `ℚ` (line 6441). -/
theorem q_eq_formula_rat (d m : ℕ) :
    (r d m : ℚ) - (c d m : ℚ) =
      ((d : ℚ) + 1 - (m : ℚ)) / ((d : ℚ) + 1) * (r d m : ℚ) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (mul_r_eq d m)
  push_cast at h
  have hDpos : (0 : ℚ) < (d : ℚ) + 1 := by
    have h0 : (0 : ℚ) ≤ (d : ℚ) := by exact_mod_cast Nat.zero_le d
    linarith
  have hD : ((d : ℚ) + 1) ≠ 0 := ne_of_gt hDpos
  field_simp [hD]
  linear_combination h

theorem q_cast_eq_formula_rat (d m : ℕ) :
    (q d m : ℚ) =
      ((d : ℚ) + 1 - (m : ℚ)) / ((d : ℚ) + 1) * (r d m : ℚ) := by
  rw [q_cast_rat]
  exact q_eq_formula_rat d m

/-- Both equalities of the `q_{d,m}` display at lines 6437–6441, stated together over `ℚ`. -/
theorem q_display_bundle_rat (d m : ℕ) :
    (q d m : ℚ) = (r d m : ℚ) - (c d m : ℚ) ∧
      (r d m : ℚ) - (c d m : ℚ) =
        ((d : ℚ) + 1 - (m : ℚ)) / ((d : ℚ) + 1) * (r d m : ℚ) :=
  ⟨q_cast_rat d m, q_eq_formula_rat d m⟩

theorem r_eq_c_self_succ (d : ℕ) : r d (d + 1) = c d (d + 1) := by
  unfold r c
  exact Nat.choose_symm_add

theorem q_eq_zero_self_succ (d : ℕ) : q d (d + 1) = 0 := by
  simp [q, r_eq_c_self_succ]

theorem q_eq_zero_iff (d m : ℕ) : q d m = 0 ↔ m = d + 1 := by
  constructor
  · intro hq
    have hmul := mul_q_eq d m
    rw [hq, mul_zero] at hmul
    have hr : (r d m : ℤ) ≠ 0 := by
      have hp := r_pos d m
      omega
    rcases mul_eq_zero.mp hmul.symm with h1 | h2
    · omega
    · exact absurd h2 hr
  · rintro rfl
    exact q_eq_zero_self_succ d

theorem q_pos_iff (d m : ℕ) : 0 < q d m ↔ m ≤ d := by
  have hDpos : (0 : ℤ) < (d : ℤ) + 1 := by
    have h0 : (0 : ℤ) ≤ (d : ℤ) := by exact_mod_cast Nat.zero_le d
    linarith
  have hr : (0 : ℤ) < (r d m : ℤ) := by
    have hp := r_pos d m
    omega
  constructor
  · intro hq
    have hprod : (0 : ℤ) < ((d : ℤ) + 1) * q d m := mul_pos hDpos hq
    rw [mul_q_eq] at hprod
    rcases mul_pos_iff.mp hprod with ⟨h1, _⟩ | ⟨_, h2⟩
    · omega
    · omega
  · intro hm
    have hmul := mul_q_eq d m
    have hfac : (0 : ℤ) < (d : ℤ) + 1 - (m : ℤ) := by
      have hm' : (m : ℤ) ≤ (d : ℤ) := by exact_mod_cast hm
      linarith
    have hprod : (0 : ℤ) < ((d : ℤ) + 1) * q d m := by
      rw [hmul]
      exact mul_pos hfac hr
    rcases mul_pos_iff.mp hprod with ⟨_, hq'⟩ | ⟨hneg, _⟩
    · exact hq'
    · omega

theorem c_lt_r_iff (d m : ℕ) : c d m < r d m ↔ m ≤ d := by
  rw [← q_pos_iff]
  unfold q
  rw [sub_pos]
  constructor <;> intro h <;> omega

theorem q_pos_of_le {d m : ℕ} (h : m ≤ d) : 0 < q d m := (q_pos_iff d m).mpr h

theorem c_lt_r_of_le {d m : ℕ} (h : m ≤ d) : c d m < r d m := (c_lt_r_iff d m).mpr h

theorem q_pos_of_one_le_le {d m : ℕ} (_hm1 : 1 ≤ m) (hmd : m ≤ d) : 0 < q d m :=
  q_pos_of_le hmd

theorem c_lt_r_of_one_le_le {d m : ℕ} (_hm1 : 1 ≤ m) (hmd : m ≤ d) : c d m < r d m :=
  c_lt_r_of_le hmd

/-- Linear coefficient model `R_m = r_{d,m} • A + c_{d,m} • K` in an additive commutative group. -/
def Rlin {V : Type*} [AddCommGroup V] (d m : ℕ) (A K : V) : V :=
  r d m • A + c d m • K

/-- Linear coefficient model `D_m = R_m + c_{d,m} • B` (paper line 3358). -/
def Dlin {V : Type*} [AddCommGroup V] (d m : ℕ) (Rm B : V) : V :=
  Rm + c d m • B

/-- Coefficient identity `D_m - c_{d,m}(K + B) = r_{d,m} A` with natural scalars (line 3379). -/
theorem Dlin_sub_eq {V : Type*} [AddCommGroup V] (d m : ℕ) (A K B : V) :
    Dlin d m (Rlin d m A K) B - c d m • (K + B) = r d m • A := by
  simp only [Dlin, Rlin, smul_add]
  abel

/-- Coefficient identity `D_m - c_{d,m}(K + B) = r_{d,m} A` with integer scalars. -/
theorem D_sub_eq_zsmul {V : Type*} [AddCommGroup V] (d m : ℕ) (R A K B : V)
    (hR : R = (r d m : ℤ) • A + (c d m : ℤ) • K) :
    (R + (c d m : ℤ) • B) - (c d m : ℤ) • (K + B) = (r d m : ℤ) • A := by
  rw [hR, smul_add]
  abel

/-- Anticanonical combination `r • (-K) + c • K = q_{d,m} • (-K)`. -/
theorem anticanonical_zsmul {V : Type*} [AddCommGroup V] (d m : ℕ) (v : V) :
    (r d m : ℤ) • (-v) + (c d m : ℤ) • v = (q d m : ℤ) • (-v) := by
  unfold q
  module

theorem Rlin_one_two {V : Type*} [AddCommGroup V] (A K : V) :
    Rlin 1 2 A K = (3 : ℕ) • A + (3 : ℕ) • K := by
  unfold Rlin
  rw [r_one_two, c_one_two]

theorem coeff_pair_one_two : (r 1 2, c 1 2) = (3, 3) := by
  rw [r_one_two, c_one_two]

end JetNumerics
end Papers.arxiv_2612_25799
