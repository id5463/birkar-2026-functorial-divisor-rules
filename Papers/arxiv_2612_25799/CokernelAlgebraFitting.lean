module
public import Mathlib
public import TauCeti.RingTheory.FittingIdeal.Determinant

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace CokernelAlgebra

/-!
# Determinant ideals, `Fitt_0` of square cokernels, change of basis, and annihilation

Pure algebraic core for §4 of Birkar, *Functorial divisor rules and moduli of polarised varieties*
(`prop-determinantal-divisor`, items (4), (3) and the Smith-normal-form / change-of-basis steps).
All statements here concern commutative rings and square presentations.
-/

section FittingDet

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix form of `Fitt_0 (coker A) = (det A)` for a square presentation matrix. -/
theorem fittingIdeal_coker_mulVecLin_eq_span_det (A : Matrix ι ι R) :
    TauCeti.fittingIdeal R ((ι → R) ⧸ LinearMap.range A.mulVecLin) 0 = Ideal.span {A.det} :=
  Matrix.fittingIdeal_coker_zero_eq_span_det A

/-- Linear-map form of `Fitt_0 (coker φ) = (det φ)` on a finite free module. -/
theorem fittingIdeal_coker_linearMap_eq_span_det {F : Type*} [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] (φ : F →ₗ[R] F) :
    TauCeti.fittingIdeal R (F ⧸ LinearMap.range φ) 0 = Ideal.span {φ.det} :=
  LinearMap.fittingIdeal_coker_zero_eq_span_det φ

/-- Vanishing of `Fitt_0` of a square cokernel as an ideal iff `det A = 0`. -/
theorem fittingIdeal_coker_eq_bot_iff_det_eq_zero (A : Matrix ι ι R) :
    TauCeti.fittingIdeal R ((ι → R) ⧸ LinearMap.range A.mulVecLin) 0 = ⊥ ↔ A.det = 0 := by
  rw [fittingIdeal_coker_mulVecLin_eq_span_det, Ideal.span_singleton_eq_bot]

/-- Unit-ideal criterion for `Fitt_0` of a square cokernel. -/
theorem fittingIdeal_coker_eq_top_iff_isUnit_det (A : Matrix ι ι R) :
    TauCeti.fittingIdeal R ((ι → R) ⧸ LinearMap.range A.mulVecLin) 0 = ⊤ ↔ IsUnit A.det := by
  rw [fittingIdeal_coker_mulVecLin_eq_span_det, Ideal.span_singleton_eq_top]

/-- The determinant ideal is the unit ideal iff `det A` is a unit. -/
theorem span_det_eq_top_iff_isUnit_det (A : Matrix ι ι R) :
    Ideal.span {A.det} = ⊤ ↔ IsUnit A.det :=
  Ideal.span_singleton_eq_top

/-- The determinant ideal is the zero ideal iff `det A = 0`. -/
theorem span_det_eq_bot_iff_det_eq_zero (A : Matrix ι ι R) :
    Ideal.span {A.det} = ⊥ ↔ A.det = 0 :=
  Ideal.span_singleton_eq_bot

/-- Determinant ideals multiply along matrix products: `(B * A)` has ideal `(det B) * (det A)`. -/
theorem span_det_mul_matrix (A B : Matrix ι ι R) :
    Ideal.span {(B * A).det} = Ideal.span {B.det} * Ideal.span {A.det} := by
  rw [Matrix.det_mul]
  exact (Ideal.span_singleton_mul_span_singleton _ _).symm

/-- Determinant ideal containment under composition: `(B * A)`-ideal is contained in `(det A)`. -/
theorem span_det_mul_matrix_le_det_right (A B : Matrix ι ι R) :
    Ideal.span {(B * A).det} ≤ Ideal.span {A.det} := by
  rw [Ideal.span_singleton_le_span_singleton, Matrix.det_mul]
  exact ⟨B.det, mul_comm _ _⟩

/-- Determinant ideal containment under composition: `(A * B)`-ideal is contained in `(det A)`. -/
theorem span_det_mul_matrix_le_det_left (A B : Matrix ι ι R) :
    Ideal.span {(A * B).det} ≤ Ideal.span {A.det} := by
  rw [Ideal.span_singleton_le_span_singleton, Matrix.det_mul]
  exact ⟨B.det, rfl⟩

/-- Left scaling by a matrix with unit determinant does not change the determinant ideal. -/
theorem span_det_unit_mul_eq (U A : Matrix ι ι R) (hU : IsUnit U.det) :
    Ideal.span {(U * A).det} = Ideal.span {A.det} := by
  rw [Matrix.det_mul]
  exact Ideal.span_singleton_mul_left_unit hU A.det

/-- Right scaling by a matrix with unit determinant does not change the determinant ideal. -/
theorem span_det_mul_unit_eq (A V : Matrix ι ι R) (hV : IsUnit V.det) :
    Ideal.span {(A * V).det} = Ideal.span {A.det} := by
  rw [Matrix.det_mul]
  exact Ideal.span_singleton_mul_right_unit hV A.det

/-- Changing both row and column bases multiplies the determinant by a unit; ideal form. -/
theorem span_det_change_basis_eq (U A V : Matrix ι ι R) (hU : IsUnit U.det) (hV : IsUnit V.det) :
    Ideal.span {(U * A * V).det} = Ideal.span {A.det} := by
  rw [Matrix.det_mul, Matrix.det_mul, Ideal.span_singleton_mul_right_unit hV,
    Ideal.span_singleton_mul_left_unit hU]

/-- Changing both row and column bases scales the determinant by an explicit unit of `R`. -/
theorem det_change_basis_eq_unit_mul (U A V : Matrix ι ι R) (hU : IsUnit U.det) (hV : IsUnit V.det) :
    ∃ u : Rˣ, (U * A * V).det = (u : R) * A.det := by
  refine ⟨hU.unit * hV.unit, ?_⟩
  rw [Units.val_mul, hU.unit_spec, hV.unit_spec, Matrix.det_mul, Matrix.det_mul]
  ring

/-- Conjugation by mutually inverse matrices preserves the determinant ideal. -/
theorem span_det_conj_of_mul_eq_one (U V A : Matrix ι ι R) (hUV : U * V = 1) (hVU : V * U = 1) :
    Ideal.span {(U * A * V).det} = Ideal.span {A.det} := by
  have hdet : (U * A * V).det = A.det := Matrix.det_conj_of_mul_eq_one hUV hVU
  rw [hdet]

/-- Conjugation `U * A * U⁻¹` by an invertible matrix preserves the determinant ideal. -/
theorem span_det_conj_nonsing_inv_eq (U A : Matrix ι ι R) (hU : IsUnit U.det) :
    Ideal.span {(U * A * U⁻¹).det} = Ideal.span {A.det} := by
  exact span_det_conj_of_mul_eq_one U U⁻¹ A
    (Matrix.mul_nonsing_inv (A := U) hU) (Matrix.nonsing_inv_mul (A := U) hU)

/-- Conjugation of an endomorphism by a linear equivalence preserves `LinearMap.det`. -/
theorem linearMap_det_conj_eq {F N : Type*} [AddCommGroup F] [Module R F]
    [AddCommGroup N] [Module R N] (φ : F →ₗ[R] F) (e : F ≃ₗ[R] N) :
    LinearMap.det ((e : F →ₗ[R] N) ∘ₗ φ ∘ₗ (e.symm : N →ₗ[R] F)) = LinearMap.det φ :=
  LinearMap.det_conj φ e

/-- Determinant ideal invariance under linear conjugation (ideal generated by `LinearMap.det`). -/
theorem span_det_conj_linearEquiv_eq {F N : Type*} [AddCommGroup F] [Module R F]
    [AddCommGroup N] [Module R N] (φ : F →ₗ[R] F) (e : F ≃ₗ[R] N) :
    Ideal.span {LinearMap.det ((e : F →ₗ[R] N) ∘ₗ φ ∘ₗ (e.symm : N →ₗ[R] F))} =
      Ideal.span {φ.det} := by
  rw [LinearMap.det_conj]

/-- Maximal minors of a submodule mapped by an endomorphism: ideal of `det φ` times maximal minors. -/
theorem minorsIdeal_map_finrank_eq_span_det_mul {F : Type*} [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] (φ : F →ₗ[R] F) (N : Submodule R F) :
    (N.map φ).minorsIdeal (Module.finrank R F) =
      Ideal.span {φ.det} * N.minorsIdeal (Module.finrank R F) :=
  LinearMap.minorsIdeal_map_finrank φ N

/-- Maximal minors of the range of `A.mulVecLin` form the principal determinant ideal. -/
theorem minorsIdeal_range_mulVecLin_eq_span_det (A : Matrix ι ι R) :
    (LinearMap.range A.mulVecLin).minorsIdeal (Module.finrank R (ι → R)) =
      Ideal.span {A.det} := by
  rw [LinearMap.minorsIdeal_range_finrank_eq_span_det, Matrix.det_mulVecLin]

/-- Maximal minors of a mapped submodule for a matrix map, stated with `det A`. -/
theorem minorsIdeal_map_mulVecLin_finrank (A : Matrix ι ι R) (N : Submodule R (ι → R)) :
    (N.map A.mulVecLin).minorsIdeal (Module.finrank R (ι → R)) =
      Ideal.span {A.det} * N.minorsIdeal (Module.finrank R (ι → R)) := by
  have h := LinearMap.minorsIdeal_map_finrank A.mulVecLin N
  rw [Matrix.det_mulVecLin] at h
  exact h

/-- `Fitt_0` of a square cokernel is contained in the module annihilator. -/
theorem span_det_le_annihilator_coker (A : Matrix ι ι R) :
    Ideal.span {A.det} ≤ Module.annihilator R ((ι → R) ⧸ LinearMap.range A.mulVecLin) := by
  rw [← fittingIdeal_coker_mulVecLin_eq_span_det A]
  exact TauCeti.fittingIdeal_zero_le_annihilator

/-- Elementary Cramer/adjugate form: `det A • v` lies in the column range of `A` for every vector `v`. -/
theorem det_smul_mem_range_mulVec (A : Matrix ι ι R) (v : ι → R) :
    A.det • v ∈ LinearMap.range A.mulVecLin := by
  refine LinearMap.mem_range.2 ⟨A.adjugate.mulVec v, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Linear-map version of Cramer's determinant annihilation on the domain vector space. -/
theorem linearMap_det_smul_mem_range {F : Type*} [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] (φ : F →ₗ[R] F) (v : F) :
    φ.det • v ∈ LinearMap.range φ :=
  φ.det_smul_mem_range v

/-- The annihilator containment for `Fitt_0` restated via `Module.mem_annihilator`. -/
theorem det_mem_annihilator_coker (A : Matrix ι ι R) (c : R) (hc : c ∈ Ideal.span {A.det}) :
    c ∈ Module.annihilator R ((ι → R) ⧸ LinearMap.range A.mulVecLin) :=
  span_det_le_annihilator_coker A hc

end FittingDet

section ScalarInvariance

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unit criterion over a field proved directly from inverses and units. -/
theorem isUnit_iff_ne_zero_in_field {K : Type*} [Field K] (a : K) : IsUnit a ↔ a ≠ 0 := by
  constructor
  · intro h ha
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 h
    rw [ha, zero_mul] at hb
    exact zero_ne_one hb
  · intro ha
    refine ⟨⟨a, a⁻¹, mul_inv_cancel₀ ha, ?_⟩, rfl⟩
    rw [mul_comm]
    exact mul_inv_cancel₀ ha

/-- Multiplying a matrix by a unit scales its determinant by an explicit unit (`c_f ^ r` factor). -/
theorem det_smul_eq_unit_mul (A : Matrix ι ι R) (c : R) (hc : IsUnit c) :
    ∃ u : Rˣ, (c • A).det = (u : R) * A.det := by
  refine ⟨((IsUnit.pow (Fintype.card ι) hc).unit), ?_⟩
  rw [Matrix.det_smul, IsUnit.unit_spec]

/-- Multiplying a matrix by a unit scalar does not change its determinant ideal. -/
theorem span_det_smul_unit_eq (A : Matrix ι ι R) (c : R) (hc : IsUnit c) :
    Ideal.span {(c • A).det} = Ideal.span {A.det} := by
  rw [Matrix.det_smul]
  exact Ideal.span_singleton_mul_left_unit (IsUnit.pow (Fintype.card ι) hc) A.det

/-- Over a field, multiplying by a nonzero scalar does not change the determinant ideal (`constr:1986`). -/
theorem span_det_smul_ne_zero_field_eq {K : Type*} [Field K] (A : Matrix ι ι K) (c : K)
    (hc : c ≠ 0) : Ideal.span {(c • A).det} = Ideal.span {A.det} :=
  span_det_smul_unit_eq A c ((isUnit_iff_ne_zero_in_field c).2 hc)

end ScalarInvariance

end CokernelAlgebra
end Papers.arxiv_2612_25799
