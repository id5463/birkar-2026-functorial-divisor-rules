module
public import Mathlib
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.FittingIdeal.Determinant
public import TauCeti.RingTheory.FittingIdeal.Prod
public import Papers.arxiv_2612_25799.CokernelAlgebraDiagonal

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace CokernelWave2

/-!
# DVR uniformizer quotient lengths and diagonal cokernel multiplicities

Pure commutative algebra core for `prop-determinantal-divisor` item (2)
(`mult_P D_Φ = length_{O_{X,η_P}}(coker Φ_{η_P})`, TeX lines 1880–1886 and 1922–1941):
in a discrete valuation ring `R` with uniformizer `π` (irreducible element), the length of
`R ⧸ (π ^ a)` is `a`, scaling by a unit preserves the principal ideal and its length, and for a
diagonal matrix `diag(π ^ aᵢ)` the cokernel length is `∑ i, a i` while its determinant and
`Fitt_0` ideals are the maximal ideal power `m ^ (∑ i, a i)`.
-/

section DVRQuotientLength

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- For an irreducible element (uniformizer) `π` in a DVR, `(π ^ a)` is the `a`-th power of the maximal ideal. -/
theorem span_pow_irreducible_eq_maximalIdeal_pow {π : R} (hπ : Irreducible π) (a : ℕ) :
    Ideal.span {(π : R) ^ a} = IsLocalRing.maximalIdeal R ^ a := by
  rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]

/-- Principal quotient by `π ^ a` has `Module.length` equal to `a` (including `a = 0`). -/
theorem length_quotient_span_pow_irreducible {π : R} (hπ : Irreducible π) (a : ℕ) :
    Module.length R (R ⧸ Ideal.span {π ^ a}) = a := by
  rw [span_pow_irreducible_eq_maximalIdeal_pow hπ a]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal a

/-- Uniformizers exist in a DVR and every irreducible generator satisfies the length formula. -/
theorem exists_uniformizer_forall_length_span_pow :
    ∃ π : R, Irreducible π ∧ ∀ a : ℕ, Module.length R (R ⧸ Ideal.span {π ^ a}) = a := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact ⟨π, hπ, fun a => length_quotient_span_pow_irreducible hπ a⟩

/-- The exponent-zero case of the uniformizer quotient length formula. -/
theorem length_quotient_span_pow_zero {π : R} (hπ : Irreducible π) :
    Module.length R (R ⧸ Ideal.span {(π : R) ^ 0}) = 0 := by
  simpa using length_quotient_span_pow_irreducible hπ 0

/-- An ideal equal to `(π ^ a)` has quotient length `a`. -/
theorem length_quotient_ideal_eq_of_eq_span_pow {I : Ideal R} {π : R} (hπ : Irreducible π)
    {a : ℕ} (hI : I = Ideal.span {π ^ a}) : Module.length R (R ⧸ I) = a := by
  rw [hI]
  exact length_quotient_span_pow_irreducible hπ a

/-- Scaling `π ^ a` by a unit `u` does not change the principal ideal nor its quotient length. -/
theorem length_quotient_span_unit_mul_pow {π : R} (hπ : Irreducible π) {u : Rˣ} {a : ℕ} {x : R}
    (hx : x = (u : R) * π ^ a) : Module.length R (R ⧸ Ideal.span {x}) = a := by
  have hspan : Ideal.span {x} = Ideal.span {(π : R) ^ a} := by
    rw [hx]
    exact Ideal.span_singleton_mul_left_unit ⟨u, rfl⟩ ((π : R) ^ a)
  exact length_quotient_span_eq_of_eq_span_pow hπ hspan

/-- Every nonzero element `x` of a DVR generates some `(π ^ a)`, with quotient length `a`. -/
theorem exists_length_quotient_span_of_ne_zero {π : R} (hπ : Irreducible π) {x : R}
    (hx : x ≠ 0) :
    ∃ a : ℕ, Module.length R (R ⧸ Ideal.span {x}) = a ∧
      Ideal.span {x} = Ideal.span {(π : R) ^ a} := by
  obtain ⟨a, u, hxa⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  refine ⟨a, length_quotient_span_unit_mul_pow hπ hxa, ?_⟩
  rw [hxa]
  exact Ideal.span_singleton_mul_left_unit ⟨u, rfl⟩ ((π : R) ^ a)

end DVRQuotientLength

section DVRDiagonalCokernel

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal matrix with entries `π ^ aᵢ` has cokernel length `∑ i, a i` (as an `ENat` sum). -/
theorem length_coker_diagonal_pow_eq_sum {π : R} (hπ : Irreducible π) (a : ι → ℕ) :
    Module.length R
        ((ι → R) ⧸ LinearMap.range (Matrix.diagonal (fun i => π ^ a i)).mulVecLin) =
      ∑ i, ((a i : ENat)) := by
  rw [Papers.arxiv_2612_25799.CokernelAlgebra.length_coker_diagonal_eq_sum_length]
  exact Finset.sum_congr rfl (fun i _ => length_quotient_span_pow_irreducible hπ (a i))

/-- Diagonal matrix with entries `π ^ aᵢ` has cokernel length equal to the natural sum `∑ i, a i`. -/
theorem length_coker_diagonal_pow_eq_cast_sum {π : R} (hπ : Irreducible π) (a : ι → ℕ) :
    Module.length R
        ((ι → R) ⧸ LinearMap.range (Matrix.diagonal (fun i => π ^ a i)).mulVecLin) =
      ((∑ i, a i : ℕ) : ENat) := by
  rw [Nat.cast_sum]
  exact length_coker_diagonal_pow_eq_sum hπ a

/-- Determinant ideal of `diag(π ^ aᵢ)` is the maximal ideal power `m ^ (∑ i, a i)`. -/
theorem span_det_diagonal_pow_eq_maximalIdeal_pow {π : R} (hπ : Irreducible π) (a : ι → ℕ) :
    Ideal.span {(Matrix.diagonal (fun i => π ^ a i)).det} =
      IsLocalRing.maximalIdeal R ^ (∑ i, a i) := by
  simp only [Matrix.det_diagonal]
  have hprod : (∏ i, (π : R) ^ a i) = (π : R) ^ (∑ i, a i) :=
    Finset.prod_pow_eq_pow_sum (Finset.univ : Finset ι) a π
  rw [hprod, ← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]

/-- `Fitt_0` of the cokernel of `diag(π ^ aᵢ)` equals the maximal ideal power `m ^ (∑ i, a i)`. -/
theorem fittingIdeal_coker_diagonal_pow_eq_maximalIdeal_pow {π : R} (hπ : Irreducible π)
    (a : ι → ℕ) :
    TauCeti.fittingIdeal R
        ((ι → R) ⧸ LinearMap.range (Matrix.diagonal (fun i => π ^ a i)).mulVecLin) 0 =
      IsLocalRing.maximalIdeal R ^ (∑ i, a i) := by
  rw [Matrix.fittingIdeal_coker_zero_eq_span_det]
  exact span_det_diagonal_pow_eq_maximalIdeal_pow hπ a

/-- `Fitt_0` of `∏ᵢ R/(π ^ aᵢ)` also equals `m ^ (∑ i, a i)` (via product-module Fitt_0 multiplicativity). -/
theorem fittingIdeal_pi_quot_span_pow_eq_maximalIdeal_pow {π : R} (hπ : Irreducible π)
    (a : ι → ℕ) :
    TauCeti.fittingIdeal R (∀ i, R ⧸ Ideal.span {(π : R) ^ a i}) 0 =
      IsLocalRing.maximalIdeal R ^ (∑ i, a i) := by
  have hpi : TauCeti.fittingIdeal R (∀ i, R ⧸ Ideal.span {(π : R) ^ a i}) 0 =
      ∏ i, Ideal.span {(π : R) ^ a i} := by
    rw [TauCeti.fittingIdeal_pi_zero (R := R) (M := fun i : ι => R ⧸ Ideal.span {(π : R) ^ a i})]
    simp only [TauCeti.fittingIdeal_quotient_zero]
  rw [hpi, Ideal.prod_span_singleton]
  have hprod : (∏ i, (π : R) ^ a i) = (π : R) ^ (∑ i, a i) :=
    Finset.prod_pow_eq_pow_sum (Finset.univ : Finset ι) a π
  rw [hprod]
  exact span_pow_irreducible_eq_maximalIdeal_pow hπ (∑ i, a i)

/-- Headline DVR algebraic identity: diagonal cokernel length is `∑ i, a i` and its `Fitt_0`
ideal (determinant ideal) is `m ^ (∑ i, a i)`. -/
theorem dvr_diagonal_coker_length_and_fitt0 {π : R} (hπ : Irreducible π) (a : ι → ℕ) :
    Module.length R
        ((ι → R) ⧸ LinearMap.range (Matrix.diagonal (fun i => π ^ a i)).mulVecLin) =
      ((∑ i, a i : ℕ) : ENat) ∧
    TauCeti.fittingIdeal R
        ((ι → R) ⧸ LinearMap.range (Matrix.diagonal (fun i => π ^ a i)).mulVecLin) 0 =
      IsLocalRing.maximalIdeal R ^ (∑ i, a i) :=
  ⟨length_coker_diagonal_pow_eq_cast_sum hπ a,
    fittingIdeal_coker_diagonal_pow_eq_maximalIdeal_pow hπ a⟩

/-- PID Smith basis relation for an injective square endomorphism on a finite free coordinate module
(diagonalizing the relation lattice `range φ` in suitable bases over any DVR/PID). -/
theorem exists_smith_diagonal_basis_of_range_eq {φ : (ι → R) →ₗ[R] (ι → R)}
    (hinj : Function.Injective φ) :
    ∃ (b' : Basis ι R (ι → R)) (a : ι → R) (ab' : Basis ι R (LinearMap.range φ)),
      ∀ i, (↑(ab' i) : ι → R) = a i • b' i :=
  Submodule.exists_smith_normal_form_of_rank_eq (Pi.basisFun R ι)
    (LinearMap.finrank_range_of_inj hinj)

end DVRDiagonalCokernel

end CokernelWave2
end Papers.arxiv_2612_25799
