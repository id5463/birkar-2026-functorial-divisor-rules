# Weierstrass `R_2` / `Ψ₃` bridge modules (owner integration `bridge-weierstrass-jet`)

## Provenance and license

- Original proofs written and cloud-CI-verified in companion MITNC-1.0 repository
  `id5463/birkar-2612-25799-problem6` at commit `d893325fe068d956cd80fa99beccf850457cf178`
  (`BirkarProblem6/StringTheory/WeierstrassFlex.lean`, `WeierstrassPsiSeparable.lean`,
  `WeierstrassJetWronskian.lean`, `WeierstrassJetCartierBridge.lean`), supplied by the main research owner.
- License: original contributions remain **MIT + NO CLAUDE (`MITNC-1.0`)**, same as this repository;
  Mathlib division-polynomial and coordinate-ring APIs are Apache-2.0 upstream dependencies.
- Adapted to this repository's Lean `v4.37.0` `module` system, `public import` headers, and namespace
  `Papers.arxiv_2612_25799.WeierstrassBridge`. No `BirkarProblem6` import remains. Only standard
  axioms (`propext, Classical.choice, Quot.sound`) are used; zero `sorry`/`admit`/custom axiom/`megatheorem`.

## What is ported (66 declarations: 50 theorems + 16 defs/abbrevs)

1. `WeierstrassJetBridge.lean` (42 theorems + 11 defs):
   - `shortWeierstrassCurve f g` (`WeierstrassCurve.mk 0 0 0 f g`), Hessian/flex forms and determinant
     identities, scaling/rescaling unit-invariance of principal flex ideals, `Ψ₃` closed form
     (`3X⁴ + 6fX² + 12gX - f²`), degree 4 and nonvanishing for `3 ≠ 0`, base-change commutation.
   - `shortCubicDisc f g = 4f³ + 27g²` with `W.Δ = -16 * shortCubicDisc f g`.
   - Explicit Bézout identity `(9x³+21fx+27g)P - (3x²+4f)Ψ₃ = C Δ` over every commutative ring,
     `Ψ₃' = 12P`, `no_common_root_cubic_psiThree` (any characteristic with `Δ ≠ 0`),
     `y_ne_zero_of_flex_on_smooth_curve`, `IsCoprime Ψ₃ Ψ₃'`, `Separable`, `Squarefree`,
     `nodup_roots_short_psiThree` and `rootMultiplicity_le_one_short_psiThree` (simple affine roots).
   - Twice-scaled 2-jet matrix `scaledSecondJetMatrix` determinant closed form, identity with
     `2 * Ψ₃(x) + 24x(y² - (x³+fx+g))`, on-curve `det = 2 Ψ₃(x)` and principal ideal equality when
     `2` is a unit, map compatibility, concrete curve `y² = x³ + 1` flex `(0,1)` vs non-flex `(2,3)`
     numeric and principal-ideal witnesses.
2. `WeierstrassJetCartierBridge.lean` (8 theorems + 5 defs/abbrevs):
   - Affine coordinate ring `W.toAffine.CoordinateRing` elements `curveX`, `curveY` and curve equation
     `curveX_sq_relation` (via `AdjoinRoot.mk_eq_mk`), `weierstrassFlexSection` (`mk W (C W.Ψ₃)`),
     map compatibility, nonzerodivisor (`IsSMulRegular`) and flat quotient properties over fields,
     `eval_psi_at_curveX_eq_flexSection` (`Polynomial.ringHom_ext`), and main equality
     **`jetDeterminant_span_eq_flexSection`**: the 2-jet Wronskian determinant and the flex section
     generate the **exact same principal ideal** in the curve coordinate ring for `2 ≠ 0`.
   - Intentionally omitted upstream's custom-predicate wrapper `IsRelativeEffectiveCartier`
     (which depended on `BirkarProblem6.Rules` scheme wrappers not in this repository's dependencies).

## Statement-faithfulness and `paper-map` scope boundary

These are short Weierstrass (`L = O_E(3O)`) specializations and pure polynomial/ring facts providing
concrete non-empty model and simple-flex evidence. They are **not** attached to any `theorem_env`
unit in `paper-map.json` as `proved` or `in_progress` — in particular they never mark
`prop-relative-jet-divisors` (`prop:2968`), `lem-wronskian` (`lem:6725`), or
`cor-relative-wronskians` (`cor:6858`) as `proved`. `paper-map.json` units are intentionally left
untouched by this bridge integration; only `proof-manifest.json` gains the two new module hashes.
