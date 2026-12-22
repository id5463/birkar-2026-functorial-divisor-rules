module
public import Mathlib
public import Papers.arxiv_2612_25799.WeierstrassJetBridge

@[expose] public section

/-!
# Coordinate-ring bridge between 2-jet Wronskian determinant and flex section

Ported from MITNC-1.0 `id5463/birkar-2612-25799-problem6` (`WeierstrassFlex.lean` coordinate-ring
section and `WeierstrassJetCartierBridge.lean` at commit `d893325fe068d956cd80fa99beccf850457cf178`),
with only Mathlib-native types and proofs (the upstream custom predicate `IsRelativeEffectiveCartier`
wrapper is intentionally omitted here). Proves exact principal ideal equality in the affine
Weierstrass coordinate ring `W.toAffine.CoordinateRing` between the twice-scaled 2-jet determinant
and the coordinate-ring class of `W.Ψ₃`, plus non-zerodivisor and flat quotient properties.

Scope boundary: short Weierstrass (`L = O_E(3O)`) affine-chart algebra; not a full proof of
`prop-relative-jet-divisors`, `lem-wronskian`, or `cor-relative-wronskians`.
-/

noncomputable section

set_option autoImplicit false

namespace Papers.arxiv_2612_25799
namespace WeierstrassBridge

open Polynomial AlgebraicGeometry AlgebraicGeometry.Scheme.Hom

universe u v


/-- Affine coordinate ring of the short Weierstrass curve `W = mk 0 0 0 f g`. -/
abbrev curveCoordRing {k : Type u} [Field k] (f g : k) :
    Type u := (shortWeierstrassCurve f g).toAffine.CoordinateRing

/-- The canonical ring homomorphism from bivariate polynomials onto the curve coordinate ring. -/
noncomputable abbrev curveMk {k : Type u} [Field k] (f g : k) :
    Polynomial (Polynomial k) →+* curveCoordRing f g :=
  WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrassCurve f g).toAffine

/-- Coordinate-ring class of `x` (bivariate `C X`). -/
noncomputable def curveX {k : Type u} [Field k] (f g : k) : curveCoordRing f g :=
  curveMk f g (Polynomial.C (Polynomial.X : Polynomial k))

/-- Coordinate-ring class of `y` (outer bivariate variable). -/
noncomputable def curveY {k : Type u} [Field k] (f g : k) : curveCoordRing f g :=
  curveMk f g (Polynomial.X : Polynomial (Polynomial k))

/-- Scalar coefficients in the bivariate polynomial map correspond to the algebra structure on `A`. -/
theorem curveMk_scalar {k : Type u} [Field k] (f g a : k) :
    curveMk f g (Polynomial.C (Polynomial.C a)) = algebraMap k (curveCoordRing f g) a := by
  unfold curveMk
  rw [IsScalarTower.algebraMap_apply k (Polynomial k) (curveCoordRing f g),
    Algebra.algebraMap_eq_smul_one, WeierstrassCurve.Affine.CoordinateRing.smul, mul_one] <;> simp

/-- The standard coordinate-ring classes `(xA, yA)` satisfy the short Weierstrass equation. -/
theorem curveX_sq_relation {k : Type u} [Field k] (f g : k) :
    curveY f g ^ 2 =
      curveX f g ^ 3 + algebraMap k (curveCoordRing f g) f * curveX f g +
        algebraMap k (curveCoordRing f g) g := by
  let xB : Polynomial (Polynomial k) := Polynomial.C (Polynomial.X : Polynomial k)
  let yB : Polynomial (Polynomial k) := Polynomial.X
  let cB : Polynomial (Polynomial k) :=
    xB ^ 3 + Polynomial.C (Polynomial.C f) * xB + Polynomial.C (Polynomial.C g)
  have hyb : curveMk f g (yB ^ 2) = curveMk f g cB := by
    apply AdjoinRoot.mk_eq_mk.mpr
    refine ⟨1, ?_⟩
    rw [WeierstrassCurve.Affine.polynomial]
    dsimp [xB, yB, cB, shortWeierstrassCurve]
    simp only [Polynomial.C_0, map_add, map_sub, map_mul, map_pow, zero_mul, add_zero, zero_add]
    ring
  have hraw : curveY f g ^ 2 =
      curveX f g ^ 3 +
        curveMk f g (Polynomial.C (Polynomial.C f)) * curveX f g +
        curveMk f g (Polynomial.C (Polynomial.C g)) := by
    simpa [curveY, curveX, yB, xB, cB] using hyb
  rw [curveMk_scalar, curveMk_scalar] at hraw
  exact hraw


/-- The 3-division section in the affine Weierstrass coordinate ring. -/
def weierstrassFlexSection {R : Type u} [CommRing R] (W : WeierstrassCurve R) :
    W.toAffine.CoordinateRing :=
  WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C W.Ψ₃)

/-- Coordinate-ring base change sends the flex section to the flex section. -/
theorem map_weierstrassFlexSection {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (W : WeierstrassCurve R) :
    WeierstrassCurve.Affine.CoordinateRing.map W.toAffine φ (weierstrassFlexSection W) =
      weierstrassFlexSection (W.map φ) := by
  unfold weierstrassFlexSection
  rw [WeierstrassCurve.Affine.CoordinateRing.map_mk]
  simp

/-- The flex section is nonzero whenever `3 ≠ 0`, using the coordinate ring's
monic degree-two presentation and Mathlib's `Ψ₃_ne_zero`. -/
theorem weierstrassFlexSection_ne_zero {k : Type u} [Field k]
    (W : WeierstrassCurve k) (h3 : (3 : k) ≠ 0) :
    weierstrassFlexSection W ≠ 0 := by
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt W.toAffine.monic_polynomial
    (C_ne_zero.mpr (W.Ψ₃_ne_zero h3))
    (by rw [W.toAffine.natDegree_polynomial, natDegree_C]; norm_num)

/-- Over a field with `3 ≠ 0`, the flex section is a non-zerodivisor in the
integral affine Weierstrass coordinate ring. -/
theorem weierstrassFlexSection_isSMulRegular {k : Type u} [Field k]
    (W : WeierstrassCurve k) (h3 : (3 : k) ≠ 0) :
    IsSMulRegular W.toAffine.CoordinateRing (weierstrassFlexSection W) :=
  IsSMulRegular.of_ne_zero (weierstrassFlexSection_ne_zero W h3)

/-- The quotient by the flex section is flat over the base field: every module
over a field is free, hence flat. -/
theorem weierstrassFlexQuotient_flat {k : Type u} [Field k] (W : WeierstrassCurve k) :
    RingHom.Flat
      ((Ideal.Quotient.mk (Ideal.span ({weierstrassFlexSection W} :
        Set W.toAffine.CoordinateRing))).comp
        (algebraMap k W.toAffine.CoordinateRing)) := by
  let I : Ideal W.toAffine.CoordinateRing := Ideal.span {weierstrassFlexSection W}
  let Q : Type u := W.toAffine.CoordinateRing ⧸ I
  have hflat : Module.Flat k Q := inferInstance
  have heq :
      ((Ideal.Quotient.mk (Ideal.span ({weierstrassFlexSection W} :
        Set W.toAffine.CoordinateRing))).comp
        (algebraMap k W.toAffine.CoordinateRing)) = algebraMap k Q := by
    ext a
    rfl
  rw [heq]
  exact RingHom.flat_algebraMap_iff.mpr hflat

/-- Evaluating the mapped `Ψ₃` at the coordinate-ring `xA` equals the existing flex section. -/
theorem eval_psi_at_curveX_eq_flexSection {k : Type u} [Field k] (f g : k) :
    (shortWeierstrassCurve (algebraMap k (curveCoordRing f g) f)
      (algebraMap k (curveCoordRing f g) g)).Ψ₃.eval (curveX f g) =
      weierstrassFlexSection (shortWeierstrassCurve f g) := by
  let W := shortWeierstrassCurve f g
  let A := curveCoordRing f g
  let φ : k →+* A := algebraMap k A
  let xA : A := curveX f g
  have hhom : Polynomial.eval₂RingHom φ xA =
      (curveMk f g).comp Polynomial.C := by
    apply Polynomial.ringHom_ext
    · intro a
      show Polynomial.eval₂ φ xA (Polynomial.C a) =
        curveMk f g (Polynomial.C (Polynomial.C a))
      rw [curveMk_scalar, Polynomial.eval₂_C] <;> rfl
    · show Polynomial.eval₂ φ xA Polynomial.X =
        curveMk f g (Polynomial.C Polynomial.X)
      rw [Polynomial.eval₂_X] <;> rfl
  have h1 := congrArg (fun r : k[X] →+* A => r W.Ψ₃) hhom
  have h_eval : W.Ψ₃.eval₂ φ xA = curveMk f g (Polynomial.C W.Ψ₃) := by
    simpa [RingHom.comp_apply] using h1
  rw [map_Ψ₃_shortWeierstrassCurve φ f g]
  rw [← Polynomial.eval₂_eq_eval_map]
  simpa [weierstrassFlexSection, curveMk, W, φ, xA] using h_eval

/-- **Main ideal equality in the curve coordinate ring** (for `2 ≠ 0`):
the twice-scaled 2-jet Wronskian determinant and `weierstrassFlexSection W` generate the
exact same principal ideal. -/
theorem jetDeterminant_span_eq_flexSection {k : Type u} [Field k] (f g : k)
    (h2 : (2 : k) ≠ 0) :
    Ideal.span ({(scaledSecondJetMatrix (algebraMap k (curveCoordRing f g) f) (algebraMap k (curveCoordRing f g) g) (curveX f g) (curveY f g)).det} : Set (curveCoordRing f g)) =
      Ideal.span ({weierstrassFlexSection (shortWeierstrassCurve f g)} :
        Set (curveCoordRing f g)) := by
  let A := curveCoordRing f g
  have hu2 : IsUnit (2 : A) := by
    have hu : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr h2
    have hu2map := hu.map (algebraMap k A)
    rwa [map_ofNat] at hu2map
  have hspan := span_det_scaledSecondJet_eq_span_psi_on_curve (R := A) hu2
    (algebraMap k A f) (algebraMap k A g) (curveX f g) (curveY f g)
    (curveX_sq_relation f g)
  rw [eval_psi_at_curveX_eq_flexSection f g] at hspan
  exact hspan

end WeierstrassBridge
end Papers.arxiv_2612_25799
