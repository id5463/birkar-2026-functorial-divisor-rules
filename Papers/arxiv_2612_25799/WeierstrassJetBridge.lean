module
public import Mathlib
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
public import Mathlib.FieldTheory.Separable

@[expose] public section

/-!
# Second-jet Wronskian and Weierstrass `Ψ₃` / separability bridge (ported MITNC-1.0 algebra)

Original proofs ported from the companion MITNC-1.0 repository
`id5463/birkar-2612-25799-problem6` (`WeierstrassFlex.lean`, `WeierstrassPsiSeparable.lean`,
`WeierstrassJetWronskian.lean` at verified commit `d893325fe068d956cd80fa99beccf850457cf178`,
cloud CI green there). Original contributions remain MITNC-1.0; Mathlib retains Apache-2.0.

All proofs are pure ring/polynomial algebra or standard Mathlib division-polynomial lemmas.
Scope boundary: these are short Weierstrass (`L = O_E(3O)`) specializations and polynomial
identities; they do NOT prove the general relative jet theorem `prop-relative-jet-divisors`,
`lem-wronskian`, or `cor-relative-wronskians` in full, and are never marked as those environments.
-/

noncomputable section

set_option autoImplicit false

namespace Papers.arxiv_2612_25799
namespace WeierstrassBridge

open scoped Matrix Polynomial Polynomial.Bivariate
open Polynomial

universe u v


/-- The short Weierstrass curve `y² = x³ + fx + g`. -/
def shortWeierstrassCurve {R : Type u} [CommRing R] (f g : R) : WeierstrassCurve R :=
  .mk 0 0 0 f g

/-- The homogeneous short Weierstrass cubic `y²z - x³ - fxz² - gz³`. -/
def weierstrassCubicForm {R : Type u} [CommRing R] (f g x y z : R) : R :=
  y ^ 2 * z - x ^ 3 - f * x * z ^ 2 - g * z ^ 3

/-- The explicit Hessian matrix of `weierstrassCubicForm`. -/
def weierstrassHessianMatrix {R : Type u} [CommRing R] (f g x y z : R) :
    Matrix (Fin 3) (Fin 3) R :=
  ![![-6 * x, 0, -2 * f * z],
    ![0, 2 * z, 2 * y],
    ![-2 * f * z, 2 * y, -2 * f * x - 6 * g * z]]

/-- The closed form of the Hessian determinant. -/
def weierstrassHessianForm {R : Type u} [CommRing R] (f g x y z : R) : R :=
  8 * (3 * x * y ^ 2 + 3 * f * x ^ 2 * z + 9 * g * x * z ^ 2 - f ^ 2 * z ^ 3)

/-- The homogeneous 3-division flex form
`3x⁴ + 6fx²z² + 12gxz³ - f²z⁴`. -/
def weierstrassFlexForm {R : Type u} [CommRing R] (f g x z : R) : R :=
  3 * x ^ 4 + 6 * f * x ^ 2 * z ^ 2 + 12 * g * x * z ^ 3 - f ^ 2 * z ^ 4

/-- The determinant of the explicit Hessian matrix is the displayed closed form. -/
theorem det_weierstrassHessianMatrix {R : Type u} [CommRing R] (f g x y z : R) :
    (weierstrassHessianMatrix f g x y z).det = weierstrassHessianForm f g x y z := by
  rw [Matrix.det_fin_three]
  simp [weierstrassHessianMatrix, weierstrassHessianForm] <;> ring

/-- Multiplication by `z` relates the Hessian, the flex form, and the curve equation:
`zH = 8 flexForm + 24xF`. -/
theorem z_mul_weierstrassHessianForm {R : Type u} [CommRing R] (f g x y z : R) :
    z * weierstrassHessianForm f g x y z =
      8 * weierstrassFlexForm f g x z + 24 * x * weierstrassCubicForm f g x y z := by
  unfold weierstrassHessianForm weierstrassFlexForm weierstrassCubicForm
  ring

/-- Mathlib's `Ψ₃` for a short Weierstrass curve is exactly
`3X⁴ + 6fX² + 12gX - f²`; this is a computation of `W.Ψ₃`, not a new definition. -/
theorem Ψ₃_shortWeierstrassCurve {R : Type u} [CommRing R] (f g : R) :
    (shortWeierstrassCurve f g).Ψ₃ =
      3 * X ^ 4 + C (6 * f) * X ^ 2 + C (12 * g) * X - C (f ^ 2) := by
  simp [shortWeierstrassCurve, WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_mul, map_ofNat]
  ring

/-- Evaluating the short-form `Ψ₃` gives the dehomogenized flex form. -/
theorem eval_Ψ₃_shortWeierstrassCurve {R : Type u} [CommRing R] (f g x : R) :
    (shortWeierstrassCurve f g).Ψ₃.eval x =
      3 * x ^ 4 + 6 * f * x ^ 2 + 12 * g * x - f ^ 2 := by
  rw [Ψ₃_shortWeierstrassCurve]
  simp

/-- At `z = 1`, the flex form is exactly the value of Mathlib's short `Ψ₃`. -/
theorem weierstrassFlexForm_affine_eq_eval_Ψ₃ {R : Type u} [CommRing R] (f g x : R) :
    weierstrassFlexForm f g x 1 = (shortWeierstrassCurve f g).Ψ₃.eval x := by
  rw [eval_Ψ₃_shortWeierstrassCurve]
  simp [weierstrassFlexForm]

/-- On the affine curve (`z = 1` and `F = 0`), the Hessian is `8Ψ₃(x)`. -/
theorem weierstrassHessianForm_affine_on_curve {R : Type u} [CommRing R]
    (f g x y : R) (hF : weierstrassCubicForm f g x y 1 = 0) :
    weierstrassHessianForm f g x y 1 =
      8 * (shortWeierstrassCurve f g).Ψ₃.eval x := by
  have hz := z_mul_weierstrassHessianForm f g x y 1
  simp only [one_mul] at hz
  rw [hz, hF, weierstrassFlexForm_affine_eq_eval_Ψ₃]
  ring

/-- The flex form has weight `8` under `(f,g,x,z) ↦ (u⁴f,u⁶g,u²x,z)`. -/
theorem weierstrassFlexForm_rescale {R : Type u} [CommRing R] (u f g x z : R) :
    weierstrassFlexForm (u ^ 4 * f) (u ^ 6 * g) (u ^ 2 * x) z =
      u ^ 8 * weierstrassFlexForm f g x z := by
  unfold weierstrassFlexForm
  ring

/-- The Hessian determinant has weight `8` under the full Weierstrass rescaling. -/
theorem weierstrassHessianForm_rescale {R : Type u} [CommRing R] (u f g x y z : R) :
    weierstrassHessianForm (u ^ 4 * f) (u ^ 6 * g) (u ^ 2 * x) (u ^ 3 * y) z =
      u ^ 8 * weierstrassHessianForm f g x y z := by
  unfold weierstrassHessianForm
  ring

/-- Unit rescaling leaves the principal flex ideal unchanged. -/
theorem span_weierstrassFlexForm_rescale {R : Type u} [CommRing R]
    {u : R} (hu : IsUnit u) (f g x z : R) :
    Ideal.span ({weierstrassFlexForm (u ^ 4 * f) (u ^ 6 * g) (u ^ 2 * x) z} : Set R) =
      Ideal.span ({weierstrassFlexForm f g x z} : Set R) := by
  rw [weierstrassFlexForm_rescale]
  exact Ideal.span_singleton_mul_left_unit (hu.pow 8) (weierstrassFlexForm f g x z)

/-- Unit rescaling leaves the principal Hessian ideal unchanged. -/
theorem span_weierstrassHessianForm_rescale {R : Type u} [CommRing R]
    {u : R} (hu : IsUnit u) (f g x y z : R) :
    Ideal.span ({weierstrassHessianForm (u ^ 4 * f) (u ^ 6 * g) (u ^ 2 * x) (u ^ 3 * y) z} : Set R) =
      Ideal.span ({weierstrassHessianForm f g x y z} : Set R) := by
  rw [weierstrassHessianForm_rescale]
  exact Ideal.span_singleton_mul_left_unit (hu.pow 8) (weierstrassHessianForm f g x y z)

/-- The cubic equation is strictly functorial under every ring homomorphism. -/
theorem map_weierstrassCubicForm {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g x y z : R) :
    φ (weierstrassCubicForm f g x y z) =
      weierstrassCubicForm (φ f) (φ g) (φ x) (φ y) (φ z) := by
  simp [weierstrassCubicForm, map_sub, map_mul, map_pow]

/-- The Hessian matrix is strictly functorial under every ring homomorphism. -/
theorem map_weierstrassHessianMatrix {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g x y z : R) :
    (weierstrassHessianMatrix f g x y z).map φ =
      weierstrassHessianMatrix (φ f) (φ g) (φ x) (φ y) (φ z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weierstrassHessianMatrix, Matrix.map, map_ofNat]

/-- The Hessian determinant is strictly functorial under every ring homomorphism. -/
theorem map_weierstrassHessianForm {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g x y z : R) :
    φ (weierstrassHessianForm f g x y z) =
      weierstrassHessianForm (φ f) (φ g) (φ x) (φ y) (φ z) := by
  simp [weierstrassHessianForm, map_add, map_sub, map_mul, map_pow, map_ofNat]


/-- Short cubic discriminant factor `4f³ + 27g²` (for short `W`, Mathlib's `W.Δ = -16 * shortCubicDisc f g`). -/
def shortCubicDisc {R : Type u} [CommRing R] (f g : R) : R :=
  4 * f ^ 3 + 27 * g ^ 2

/-- Mathlib's curve discriminant `Δ` equals `-16 * shortCubicDisc f g` on short models. -/
theorem delta_eq_neg16_shortCubicDisc {R : Type u} [CommRing R] (f g : R) :
    (shortWeierstrassCurve f g).Δ = -16 * shortCubicDisc f g := by
  simp [shortWeierstrassCurve, shortCubicDisc, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- The flex form is strictly functorial under every ring homomorphism. -/
theorem map_weierstrassFlexForm {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g x z : R) :
    φ (weierstrassFlexForm f g x z) =
      weierstrassFlexForm (φ f) (φ g) (φ x) (φ z) := by
  simp [weierstrassFlexForm, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- Base change of the short curve commutes with `shortWeierstrassCurve`. -/
theorem map_shortWeierstrassCurve {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g : R) :
    (shortWeierstrassCurve f g).map φ = shortWeierstrassCurve (φ f) (φ g) := by
  ext <;> simp [shortWeierstrassCurve, WeierstrassCurve.map]

/-- The short-form identification is compatible with Mathlib's `map_Ψ₃`. -/
theorem map_Ψ₃_shortWeierstrassCurve {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g : R) :
    (shortWeierstrassCurve (φ f) (φ g)).Ψ₃ =
      ((shortWeierstrassCurve f g).Ψ₃).map φ := by
  rw [← map_shortWeierstrassCurve]
  exact WeierstrassCurve.map_Ψ₃ _ φ

/-- Reusing Mathlib's degree theorem for the short flex polynomial. -/
theorem natDegree_Ψ₃_shortWeierstrassCurve {R : Type u} [CommRing R]
    (f g : R) (h3 : (3 : R) ≠ 0) :
    (shortWeierstrassCurve f g).Ψ₃.natDegree = 4 :=
  (shortWeierstrassCurve f g).natDegree_Ψ₃ h3

/-- Reusing Mathlib's nonvanishing theorem for the short flex polynomial. -/
theorem Ψ₃_shortWeierstrassCurve_ne_zero {R : Type u} [CommRing R]
    (f g : R) (h3 : (3 : R) ≠ 0) :
    (shortWeierstrassCurve f g).Ψ₃ ≠ 0 :=
  (shortWeierstrassCurve f g).Ψ₃_ne_zero h3

/-- A concrete nonzero instance: for `f = 0`, `g = 1` over `ℤ`,
`Ψ₃ = 3X⁴ + 12X = 3X(X³ + 4)`. -/
theorem Ψ₃_zero_one :
    (shortWeierstrassCurve (0 : ℤ) 1).Ψ₃ = 3 * X * (X ^ 3 + 4) := by
  rw [Ψ₃_shortWeierstrassCurve]
  norm_num
  ring

/-- For the same concrete curve, the repository's short discriminant
`4f³ + 27g²` is `27` (Mathlib's `WeierstrassCurve.Δ` is `-16` times this). -/
theorem shortCubicDisc_zero_one :
    shortCubicDisc (0 : ℤ) 1 = 27 := by
  norm_num [shortCubicDisc]


/-- Twice-row-scaled second Wronskian matrix of `(1, x, y)` for the curve `y² = x³+fx+g`. -/
def scaledSecondJetMatrix {R : Type u} [CommRing R] (f g x y : R) :
    Matrix (Fin 3) (Fin 3) R :=
  ![![2, 0, 0],
    ![2 * x, 2 * y, 3 * x ^ 2 + f],
    ![2 * y, 3 * x ^ 2 + f, 6 * x * y]]

/-- Exact determinant polynomial before imposing the curve equation. -/
theorem det_scaledSecondJetMatrix {R : Type u} [CommRing R] (f g x y : R) :
    (scaledSecondJetMatrix f g x y).det =
      24 * x * y ^ 2 - 18 * x ^ 4 - 12 * f * x ^ 2 - 2 * f ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [scaledSecondJetMatrix] <;> ring

/-- Functoriality of the scaled jet matrix under every ring homomorphism. -/
theorem map_scaledSecondJetMatrix {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g x y : R) :
    (scaledSecondJetMatrix f g x y).map φ =
      scaledSecondJetMatrix (φ f) (φ g) (φ x) (φ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.map, scaledSecondJetMatrix, map_ofNat] <;> norm_num

/-- Exact remainder identity over every commutative ring, linking the determinant to Mathlib's
short-form third division polynomial `Ψ₃`. -/
theorem det_scaledSecondJetMatrix_eq_psi_add_curve {R : Type u} [CommRing R] (f g x y : R) :
    (scaledSecondJetMatrix f g x y).det =
      2 * (shortWeierstrassCurve f g).Ψ₃.eval x +
        24 * x * (y ^ 2 - (x ^ 3 + f * x + g)) := by
  rw [det_scaledSecondJetMatrix, eval_Ψ₃_shortWeierstrassCurve]
  ring

/-- On a point of the affine curve, the twice-scaled second Wronskian determinant is exactly
`2 Ψ₃(x)`. -/
theorem det_scaledSecondJetMatrix_on_curve {R : Type u} [CommRing R] (f g x y : R)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    (scaledSecondJetMatrix f g x y).det = 2 * (shortWeierstrassCurve f g).Ψ₃.eval x := by
  rw [det_scaledSecondJetMatrix_eq_psi_add_curve, hcurve]
  ring

/-- When `2` is a unit and `(x,y)` lies on the curve, the jet determinant and `Ψ₃(x)` generate
the exact same principal ideal, so their zero schemes and Cartier divisors agree on the chart. -/
theorem span_det_scaledSecondJet_eq_span_psi_on_curve {R : Type u} [CommRing R]
    (hu2 : IsUnit (2 : R)) (f g x y : R)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    Ideal.span ({(scaledSecondJetMatrix f g x y).det} : Set R) =
      Ideal.span ({(shortWeierstrassCurve f g).Ψ₃.eval x} : Set R) := by
  rw [det_scaledSecondJetMatrix_on_curve f g x y hcurve]
  exact Ideal.span_singleton_mul_left_unit hu2 _

/-- Ring-map compatibility of the curve-membership identity for the determinant. -/
theorem det_scaledSecondJetMatrix_map_on_curve {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (φ : R →+* S) (f g x y : R)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g) :
    φ ((scaledSecondJetMatrix f g x y).det) =
      2 * (shortWeierstrassCurve (φ f) (φ g)).Ψ₃.eval (φ x) := by
  have hmapdet : φ ((scaledSecondJetMatrix f g x y).det) =
      (scaledSecondJetMatrix (φ f) (φ g) (φ x) (φ y)).det := by
    rw [det_scaledSecondJetMatrix, det_scaledSecondJetMatrix]
    simp [map_ofNat] <;> ring <;> norm_num
  rw [hmapdet]
  apply det_scaledSecondJetMatrix_on_curve
  simpa using congrArg φ hcurve

/-- Concrete smooth curve `y² = x³ + 1` (`f=0`, `g=1`, `Δ=27≠0`): `(0,1)` is a flex point
and `(2,3)` is a point whose tangent has contact order `2`, not `3`. Their determinants are
`0` and `144`, matching `Ψ₃` values `0` and `72`. -/
theorem jetTwo_concrete_flex_and_nonflex :
    shortCubicDisc (0 : ℚ) 1 = 27 ∧
      (1 : ℚ) ^ 2 = (0 : ℚ) ^ 3 + (0 : ℚ) * 0 + 1 ∧
      (3 : ℚ) ^ 2 = (2 : ℚ) ^ 3 + (0 : ℚ) * 2 + 1 ∧
      (scaledSecondJetMatrix (0 : ℚ) 1 0 1).det = 0 ∧
      (scaledSecondJetMatrix (0 : ℚ) 1 2 3).det = 144 ∧
      (shortWeierstrassCurve (0 : ℚ) 1).Ψ₃.eval 0 = 0 ∧
      (shortWeierstrassCurve (0 : ℚ) 1).Ψ₃.eval 2 = 72 := by
  refine ⟨by norm_num [shortCubicDisc], by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [det_scaledSecondJetMatrix]; norm_num
  · rw [det_scaledSecondJetMatrix]; norm_num
  · rw [eval_Ψ₃_shortWeierstrassCurve]; norm_num
  · rw [eval_Ψ₃_shortWeierstrassCurve]; norm_num

/-- The specific non-flex point `(2,3)` separates the jet divisor from the whole curve: its
principal ideal in `ℚ` is not the zero ideal, while the flex point `(0,1)` lies in the zero scheme. -/
theorem jetTwo_concrete_principal_ideals_differ :
    Ideal.span ({(scaledSecondJetMatrix (0 : ℚ) 1 0 1).det} : Set ℚ) ≠
      Ideal.span ({(scaledSecondJetMatrix (0 : ℚ) 1 2 3).det} : Set ℚ) := by
  obtain ⟨_, _, _, h1, h2, _, _⟩ := jetTwo_concrete_flex_and_nonflex
  rw [h1, h2]
  intro hEq
  have hmem : (144 : ℚ) ∈ Ideal.span ({0} : Set ℚ) := by
    rw [hEq]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.span_singleton_zero] at hmem
  simp at hmem


/-- Polynomial `P(x) = x³ + fx + g`. -/
def cubicRightPoly {R : Type u} [CommRing R] (f g : R) : R[X] :=
  X ^ 3 + C f * X + C g

/-- Explicit polynomial `Q(x) = 3x⁴ + 6fx² + 12gx − f²`. -/
def psiThreeExplicit {R : Type u} [CommRing R] (f g : R) : R[X] :=
  C (3 : R) * X ^ 4 + C (6 * f) * X ^ 2 + C (12 * g) * X - C (f ^ 2)

/-- Bézout polynomial multiplying `P` on the left (`9x³ + 21fx + 27g`). -/
def bezCubic {R : Type u} [CommRing R] (f g : R) : R[X] :=
  C (9 : R) * X ^ 3 + C (21 * f) * X + C (27 * g)

/-- Bézout polynomial multiplying `Q` with minus sign (`3x² + 4f`). -/
def bezQuad {R : Type u} [CommRing R] (f g : R) : R[X] :=
  C (3 : R) * X ^ 2 + C (4 * f)

theorem psi_eq_psiThreeExplicit {R : Type u} [CommRing R] (f g : R) :
    (shortWeierstrassCurve f g).Ψ₃ = psiThreeExplicit f g := by
  rw [Ψ₃_shortWeierstrassCurve]
  unfold psiThreeExplicit
  simp only [map_ofNat]

/-- **Explicit ring-level Bézout identity**:
`(9x³+21fx+27g) P(x) − (3x²+4f) Ψ₃(x) = C Δ(f,g)` over every commutative ring. -/
theorem bezout_cubic_psiThree {R : Type u} [CommRing R] (f g : R) :
    bezCubic f g * cubicRightPoly f g - bezQuad f g * (shortWeierstrassCurve f g).Ψ₃ =
      C (shortCubicDisc f g) := by
  rw [psi_eq_psiThreeExplicit]
  unfold bezCubic bezQuad cubicRightPoly psiThreeExplicit shortCubicDisc
  simp only [map_add, map_sub, map_mul, map_ofNat, map_pow, map_natCast]
  ring

/-- Exact derivative formula `Ψ₃' = 12 P(x)` over every commutative ring. -/
theorem derivative_psiThreeExplicit {R : Type u} [CommRing R] (f g : R) :
    (psiThreeExplicit f g).derivative = C (12 : R) * cubicRightPoly f g := by
  unfold psiThreeExplicit cubicRightPoly
  simp only [derivative_sub, derivative_add, derivative_C_mul, derivative_X_pow,
    derivative_C, derivative_X]
  simp only [map_mul, map_ofNat, map_natCast, Nat.reduceSub, mul_zero, zero_mul,
    mul_one, one_mul, pow_one, pow_zero, zero_add, add_zero, sub_zero]
  ring

theorem derivative_short_psiThree {R : Type u} [CommRing R] (f g : R) :
    (shortWeierstrassCurve f g).Ψ₃.derivative =
      C (12 : R) * cubicRightPoly f g := by
  rw [psi_eq_psiThreeExplicit]
  exact derivative_psiThreeExplicit f g

/-- Over any field and in any characteristic, `Δ(f,g) ≠ 0` forbids a common root of `P` and `Ψ₃`. -/
theorem no_common_root_cubic_psiThree {k : Type u} [Field k] (f g x : k)
    (hΔ : shortCubicDisc f g ≠ 0)
    (hP : (cubicRightPoly f g).eval x = 0)
    (hQ : (shortWeierstrassCurve f g).Ψ₃.eval x = 0) : False := by
  have hev := congrArg (fun p : k[X] => p.eval x) (bezout_cubic_psiThree f g)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hP, hQ,
    mul_zero, zero_mul, sub_self, sub_zero] at hev
  exact hΔ hev.symm

/-- Equivalently, when `Δ ≠ 0`, a point on `y² = P(x)` with `Ψ₃(x)=0` cannot have `y = 0`
(so it is never a 2-torsion point lying on the cubic's real axis). -/
theorem y_ne_zero_of_flex_on_smooth_curve {k : Type u} [Field k] (f g x y : k)
    (hcurve : y ^ 2 = x ^ 3 + f * x + g)
    (hflex : (shortWeierstrassCurve f g).Ψ₃.eval x = 0)
    (hΔ : shortCubicDisc f g ≠ 0) : y ≠ 0 := by
  intro hy
  apply no_common_root_cubic_psiThree f g x hΔ _ hflex
  have hy2 : y ^ 2 = 0 := by rw [hy]; ring
  have hPx : x ^ 3 + f * x + g = 0 := by
    rw [← hcurve]
    exact hy2
  simp only [cubicRightPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  exact hPx

/-- From the Bézout identity and `IsUnit Δ` on a field, obtain an explicit `IsCoprime Ψ₃ P` witness. -/
theorem isCoprime_psiThree_cubicRight_of_disc_ne_zero {k : Type u} [Field k] (f g : k)
    (hΔ : shortCubicDisc f g ≠ 0) :
    IsCoprime (shortWeierstrassCurve f g).Ψ₃ (cubicRightPoly f g) := by
  have hinv : (shortCubicDisc f g)⁻¹ * shortCubicDisc f g = 1 :=
    inv_mul_cancel₀ hΔ
  refine ⟨-(C ((shortCubicDisc f g)⁻¹) * bezQuad f g),
    C ((shortCubicDisc f g)⁻¹) * bezCubic f g, ?_⟩
  calc
    -(C ((shortCubicDisc f g)⁻¹) * bezQuad f g) * (shortWeierstrassCurve f g).Ψ₃ +
          (C ((shortCubicDisc f g)⁻¹) * bezCubic f g) * cubicRightPoly f g =
        C ((shortCubicDisc f g)⁻¹) *
          (bezCubic f g * cubicRightPoly f g -
            bezQuad f g * (shortWeierstrassCurve f g).Ψ₃) := by ring
    _ = C ((shortCubicDisc f g)⁻¹) * C (shortCubicDisc f g) := by
        rw [bezout_cubic_psiThree]
    _ = 1 := by rw [← map_mul, hinv, map_one]

/-- When `12 ≠ 0` and `Δ ≠ 0`, `Ψ₃` is coprime to its formal derivative (`Ψ₃' = 12 P`). -/
theorem isCoprime_psiThree_derivative {k : Type u} [Field k] (f g : k)
    (h12 : (12 : k) ≠ 0) (hΔ : shortCubicDisc f g ≠ 0) :
    IsCoprime (shortWeierstrassCurve f g).Ψ₃
      (shortWeierstrassCurve f g).Ψ₃.derivative := by
  obtain ⟨u, v, huv⟩ := isCoprime_psiThree_cubicRight_of_disc_ne_zero f g hΔ
  have h12poly : C ((12 : k)⁻¹) * C (12 : k) = (1 : k[X]) := by
    rw [← map_mul, inv_mul_cancel₀ h12, map_one]
  refine ⟨u, v * C ((12 : k)⁻¹), ?_⟩
  rw [derivative_short_psiThree]
  calc
    u * (shortWeierstrassCurve f g).Ψ₃ + (v * C ((12 : k)⁻¹)) * (C (12 : k) * cubicRightPoly f g) =
        u * (shortWeierstrassCurve f g).Ψ₃ + (v * cubicRightPoly f g) *
          (C ((12 : k)⁻¹) * C (12 : k)) := by ring
    _ = u * (shortWeierstrassCurve f g).Ψ₃ + v * cubicRightPoly f g := by rw [h12poly, mul_one]
    _ = 1 := huv

/-- **Separability of `Ψ₃`**: under `12 ≠ 0` and `Δ ≠ 0`, Mathlib's `Separable` holds. -/
theorem separable_short_psiThree {k : Type u} [Field k] (f g : k)
    (h12 : (12 : k) ≠ 0) (hΔ : shortCubicDisc f g ≠ 0) :
    (shortWeierstrassCurve f g).Ψ₃.Separable := by
  rw [Polynomial.separable_def]
  exact isCoprime_psiThree_derivative f g h12 hΔ

/-- **Squarefreeness of `Ψ₃`** via Mathlib's `Separable.squarefree`. -/
theorem squarefree_short_psiThree {k : Type u} [Field k] (f g : k)
    (h12 : (12 : k) ≠ 0) (hΔ : shortCubicDisc f g ≠ 0) :
    Squarefree (shortWeierstrassCurve f g).Ψ₃ :=
  (separable_short_psiThree f g h12 hΔ).squarefree


/-- The roots of `Ψ₃` in any algebraic closure / over `k` are pairwise distinct (no repeated roots),
using `Polynomial.nodup_roots` explicitly on the `Separable` hypothesis. -/
theorem nodup_roots_short_psiThree {k : Type u} [Field k] (f g : k)
    (h12 : (12 : k) ≠ 0) (hΔ : shortCubicDisc f g ≠ 0) :
    ((shortWeierstrassCurve f g).Ψ₃).roots.Nodup :=
  Polynomial.nodup_roots (separable_short_psiThree f g h12 hΔ)

/-- Root multiplicity of every root of `Ψ₃` is at most `1` (simple affine flex roots). -/
theorem rootMultiplicity_le_one_short_psiThree {k : Type u} [Field k] (f g : k)
    (h12 : (12 : k) ≠ 0) (hΔ : shortCubicDisc f g ≠ 0) (x : k) :
    (shortWeierstrassCurve f g).Ψ₃.rootMultiplicity x ≤ 1 :=
  Polynomial.rootMultiplicity_le_one_of_separable (separable_short_psiThree f g h12 hΔ) x

/-- Explicit integer/quadratic certificate on the smooth curve `y² = x³ + 1` (`Δ = 27 ≠ 0`). -/
theorem psiThree_bezout_certificate_example :
    (9 * (2 : ℚ) ^ 3 + 21 * 0 * (2 : ℚ) + 27 * 1) * ((2 : ℚ) ^ 3 + 0 * 2 + 1) -
        (3 * (2 : ℚ) ^ 2 + 4 * 0) * ((shortWeierstrassCurve (0 : ℚ) 1).Ψ₃.eval 2) = 27 := by
  rw [eval_Ψ₃_shortWeierstrassCurve]
  norm_num

end WeierstrassBridge
end Papers.arxiv_2612_25799
