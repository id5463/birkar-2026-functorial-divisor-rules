module
public import Mathlib
public import Papers.arxiv_2612_25799.TargetCoreData
public import Papers.arxiv_2612_25799.TargetCoreVolume

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace TargetCore

/-- Explicit geometric theory interface collecting external geometric predicates.
Every field is a genuine `Prop`-valued predicate (or a logical implication between them);
no field is vacuous. Concrete models supply real mathematical predicates. -/
structure GeometryTheory (Obj Cls Div Z : Type*) where
  IsProjConnectedSLC : Obj → Div → ℕ → Prop
  IsSLCPair : Obj → Div → Prop
  IsSemiampleContraction : Div → Z → Prop
  IsQCartierIntegralMumford : Cls → Prop
  IsMCl : Cls → Prop
  IsAmpleOver : Cls → Z → Prop
  IsDivAmpleOver : Div → Z → Prop
  IsRelativeMumfordDiv : Div → Prop
  IsLocallyStableFamily : Obj → Div → Prop
  IsGloballyQCartierKB : Obj → Div → Prop
  IsLC : Obj → Div → Prop
  IsKlt : Obj → Div → Prop
  IsEffectiveDiv : Div → Prop
  IsDivPullback : Div → Div → Prop
  lc_of_klt : ∀ (x : Obj) (b : Div), IsKlt x b → IsLC x b

/-- Raw geometric data of a candidate polarised (or stable) minimal model `(X, B)` with class `A`
or divisor `D`, general fibre volumes and volume polynomial. Pure data, no propositional fields. -/
structure ModelData (Obj Cls Div Z FIdx : Type*) where
  carrier : Obj
  dimX : ℕ
  KX : Div
  B : Div
  D : Div
  Bcoeffs : Set ℚ
  Dcoeffs : Set ℚ
  Ztarget : Z
  A : Cls
  generalFibres : Finset FIdx
  volF : FIdx → ℚ
  fibreDim : FIdx → ℕ
  volPoly : Polynomial ℚ
  volGlobal : ℚ

/-- Membership predicate of `𝓕_slc(d, Φ_c, Γ, σ)` (paper lines 743–760, six conditions).
External geometric statements are given by applying `G`'s predicates; algebraic conditions
are direct `Set ℚ`, `ℚ`, `Finset ℚ` and polynomial equations. -/
noncomputable def PolarisedMinimalMember {Obj Cls Div Z FIdx : Type*} [AddCommGroup Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData)
    (m : ModelData Obj Cls Div Z FIdx) : Prop :=
  (G.IsProjConnectedSLC m.carrier m.B m.dimX ∧ m.dimX = Ξ.d) ∧
    (∀ q ∈ m.Bcoeffs, q ∈ coeffSet Ξ.c) ∧
    G.IsSemiampleContraction (m.KX + m.B) m.Ztarget ∧
    (G.IsQCartierIntegralMumford m.A ∧ G.IsAmpleOver m.A m.Ztarget) ∧
    (∀ i ∈ m.generalFibres, m.volF i ∈ Ξ.Gamma) ∧
    (∃ ε : ℚ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, m.volPoly.eval t = Ξ.sigma.eval t)

/-- Zero-dimensional general fibre convention `vol(A|_F) = 1` (lines 779–780). -/
noncomputable def ZeroDimFibreConvention {Obj Cls Div Z FIdx : Type*}
    (m : ModelData Obj Cls Div Z FIdx) : Prop :=
  ∀ i ∈ m.generalFibres, m.fibreDim i = 0 → m.volF i = 1

/-- Bundled `(d, Φ_c, Γ, σ)`-polarised minimal model with its six conditions and convention. -/
structure PolarisedMinimalModel {Obj Cls Div Z : Type*} (FIdx : Type*) [AddCommGroup Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData) where
  model : ModelData Obj Cls Div Z FIdx
  member : PolarisedMinimalMember G Ξ model
  zero_fibre_conv : ZeroDimFibreConvention model

theorem PolarisedMinimalMember.proj_slc_dim {Obj Cls Div Z FIdx : Type*} [AddCommGroup Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData} {m : ModelData Obj Cls Div Z FIdx}
    (h : PolarisedMinimalMember G Ξ m) :
    G.IsProjConnectedSLC m.carrier m.B m.dimX ∧ m.dimX = Ξ.d :=
  h.1

theorem PolarisedMinimalMember.coeff_mem {Obj Cls Div Z FIdx : Type*} [AddCommGroup Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData} {m : ModelData Obj Cls Div Z FIdx}
    (h : PolarisedMinimalMember G Ξ m) :
    ∀ q ∈ m.Bcoeffs, q ∈ coeffSet Ξ.c :=
  h.2.1

theorem PolarisedMinimalMember.semiample {Obj Cls Div Z FIdx : Type*} [AddCommGroup Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData} {m : ModelData Obj Cls Div Z FIdx}
    (h : PolarisedMinimalMember G Ξ m) :
    G.IsSemiampleContraction (m.KX + m.B) m.Ztarget :=
  h.2.2.1

theorem PolarisedMinimalMember.ample_over {Obj Cls Div Z FIdx : Type*} [AddCommGroup Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData} {m : ModelData Obj Cls Div Z FIdx}
    (h : PolarisedMinimalMember G Ξ m) :
    G.IsQCartierIntegralMumford m.A ∧ G.IsAmpleOver m.A m.Ztarget :=
  h.2.2.2.1

theorem PolarisedMinimalMember.fibre_vol_mem {Obj Cls Div Z FIdx : Type*} [AddCommGroup Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData} {m : ModelData Obj Cls Div Z FIdx}
    (h : PolarisedMinimalMember G Ξ m) :
    ∀ i ∈ m.generalFibres, m.volF i ∈ Ξ.Gamma :=
  h.2.2.2.2.1

theorem PolarisedMinimalMember.vol_poly_eventually_eq {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData} {m : ModelData Obj Cls Div Z FIdx}
    (h : PolarisedMinimalMember G Ξ m) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, m.volPoly.eval t = Ξ.sigma.eval t :=
  h.2.2.2.2.2

theorem PolarisedMinimalModel.vol_eq_one_of_fibreDim_zero {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData}
    (pm : PolarisedMinimalModel FIdx G Ξ) {i : FIdx}
    (hi : i ∈ pm.model.generalFibres) (hdim : pm.model.fibreDim i = 0) :
    pm.model.volF i = 1 :=
  pm.zero_fibre_conv i hi hdim

/-- Two polynomials agreeing on a nonempty rational interval `(0, ε)` are equal as polynomials.
Used for line 767 (`σ` is the intersection polynomial `(K_X + B + tA)^d` near `t = 0`). -/
theorem cy_sigma_eq_poly_of_small_t {d : ℕ} {σ : Polynomial ℚ} {v ε : ℚ} (hε : 0 < ε)
    (hσ : ∀ t ∈ Set.Ioo 0 ε, σ.eval t = v * t ^ d) :
    σ = targetPoly d v := by
  have hsub : Set.Ioo (0 : ℚ) ε ⊆
      {x : ℚ | Polynomial.eval x σ = Polynomial.eval x (targetPoly d v)} := by
    intro t ht
    change σ.eval t = (targetPoly d v).eval t
    rw [eval_targetPoly]
    exact hσ t ht
  exact Polynomial.eq_of_infinite_eval_eq σ (targetPoly d v) ((Set.Ioo_infinite hε).mono hsub)

/-- Degree of `σ` equals `d` when `σ` equals `v · t^d` near `0` with `v ≠ 0` (line 771). -/
theorem cy_sigma_natDegree {d : ℕ} {σ : Polynomial ℚ} {v ε : ℚ} (hε : 0 < ε) (hv : v ≠ 0)
    (hσ : ∀ t ∈ Set.Ioo 0 ε, σ.eval t = v * t ^ d) : σ.natDegree = d := by
  rw [cy_sigma_eq_poly_of_small_t hε hσ]
  exact targetPoly_natDegree_eq d hv

/-- Positivity of `σ(t)` for small positive `t` from `σ(t) = v · t^d` (line 777). -/
theorem cy_sigma_eval_pos {d : ℕ} {σ : Polynomial ℚ} {v t ε : ℚ} (hε : 0 < ε) (hv : 0 < v)
    (hσ : ∀ t ∈ Set.Ioo 0 ε, σ.eval t = v * t ^ d) (ht : t ∈ Set.Ioo 0 ε) : 0 < σ.eval t := by
  rw [cy_sigma_eq_poly_of_small_t hε (fun s hs => hσ s hs)]
  exact eval_targetPoly_pos hv ht.1

/-- When `K_X + B = 0` (`_hCY`) and the volume polynomial is `targetPoly d volGlobal`,
`σ` equals `targetPoly d volGlobal` as a polynomial (`σ(t) = vol(A) · t^d`, line 777). -/
theorem sigma_eq_targetPoly_of_CY {Obj Cls Div Z FIdx : Type*} [AddCommGroup Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData} {m : ModelData Obj Cls Div Z FIdx}
    (hmem : PolarisedMinimalMember G Ξ m) (_hCY : m.KX + m.B = 0)
    (hvolPoly : m.volPoly = targetPoly Ξ.d m.volGlobal) :
    Ξ.sigma = targetPoly Ξ.d m.volGlobal := by
  rcases hmem with ⟨_h1, _h2, _h3, _h4, _h5, hex⟩
  rcases hex with ⟨ε, hε, heq⟩
  apply cy_sigma_eq_poly_of_small_t hε
  intro t ht
  have h1 := (heq t ht).symm
  rw [hvolPoly, eval_targetPoly] at h1
  exact h1

/-- Pointwise form of `σ(t) = vol(A) · t^d` for `0 < t ≪ 1` (line 777). -/
theorem sigma_eval_eventually_of_CY {Obj Cls Div Z FIdx : Type*} [AddCommGroup Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData} {m : ModelData Obj Cls Div Z FIdx}
    (hmem : PolarisedMinimalMember G Ξ m) (_hCY : m.KX + m.B = 0)
    (hvolPoly : m.volPoly = targetPoly Ξ.d m.volGlobal) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, Ξ.sigma.eval t = m.volGlobal * t ^ Ξ.d := by
  rcases hmem with ⟨_h1, _h2, _h3, _h4, _h5, hex⟩
  rcases hex with ⟨ε, hε, heq⟩
  refine ⟨ε, hε, ?_⟩
  intro t ht
  have h1 := (heq t ht).symm
  rw [hvolPoly, eval_targetPoly] at h1
  exact h1

/-- Two volume polynomials `targetPoly d volGlobal` and `targetPoly d v` being equal forces
`volGlobal = v` (evaluating at `t = 1`). -/
theorem volGlobal_eq_of_volPoly_eq {Obj Cls Div Z FIdx : Type*}
    (Ξ : NumericalData) (m : ModelData Obj Cls Div Z FIdx) {v : ℚ}
    (hvolGlobal : m.volPoly = targetPoly Ξ.d m.volGlobal)
    (hvolv : m.volPoly = targetPoly Ξ.d v) :
    m.volGlobal = v := by
  have hEq : targetPoly Ξ.d m.volGlobal = targetPoly Ξ.d v := hvolGlobal.symm.trans hvolv
  have hEval := congrArg (fun p : Polynomial ℚ => p.eval (1 : ℚ)) hEq
  rw [eval_targetPoly, eval_targetPoly] at hEval
  simpa using hEval

/-- Combined Calabi–Yau volume conclusions (`vol(A) = v ∈ Γ`, `σ = v t^d`, `deg σ = d`, positivity)
from `K_X + B = 0`, `v ∈ Γ`, and the small-`t` volume polynomial identities. -/
theorem cy_vol_mem_Gamma_and_sigma {Obj Cls Div Z FIdx : Type*} [AddCommGroup Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData} {m : ModelData Obj Cls Div Z FIdx}
    {v : ℚ} (hmem : PolarisedMinimalMember G Ξ m) (_hCY : m.KX + m.B = 0)
    (hvolv : m.volPoly = targetPoly Ξ.d v) (hv : v ∈ Ξ.Gamma)
    (hvolGlobal : m.volPoly = targetPoly Ξ.d m.volGlobal) :
    m.volGlobal = v ∧ m.volGlobal ∈ Ξ.Gamma ∧ Ξ.sigma = targetPoly Ξ.d v ∧
      0 < v ∧ Ξ.sigma.natDegree = Ξ.d ∧ ∀ t : ℚ, 0 < t → 0 < Ξ.sigma.eval t := by
  have hv0 : 0 < v := Ξ.hGamma_pos v hv
  have hsigG : Ξ.sigma = targetPoly Ξ.d m.volGlobal :=
    sigma_eq_targetPoly_of_CY hmem _hCY hvolGlobal
  have hveq : m.volGlobal = v := volGlobal_eq_of_volPoly_eq Ξ m hvolGlobal hvolv
  have hsig : Ξ.sigma = targetPoly Ξ.d v := by
    rw [← hveq]
    exact hsigG
  refine ⟨hveq, ?_, hsig, hv0, ?_, ?_⟩
  · rw [hveq]
    exact hv
  · rw [hsig]
    exact targetPoly_natDegree_eq Ξ.d (ne_of_gt hv0)
  · intro t ht
    rw [hsig]
    exact eval_targetPoly_pos hv0 ht

/-- Raw data of a family `(X, B), A → S` with geometric fibres indexed by `GP`
and fibre model data given by `fibreModel` (divisorial pullback recorded by `G.IsDivPullback`). -/
structure FamilyData (Obj Base Cls Div Z GP FIdx : Type*) where
  carrier : Obj
  base : Base
  B : Div
  M : Div
  A : Cls
  geomPts : Set GP
  fibreModel : GP → ModelData Obj Cls Div Z FIdx

/-- Membership predicate of a family of `(d, Φ_c, Γ, σ)`-polarised minimal models
(lines 785–800):
1. `(X, B) → S` projective locally stable family;
2. `B = c • M` with `M` a relative Mumford divisor;
3. `A ∈ MCl(X/S)` (`Q`-Cartier integral relative Mumford class);
4. `K_{X/S} + B` globally `Q`-Cartier over `S`;
5. every geometric fibre belongs to `𝓕_slc(d, Φ_c, Γ, σ)`;
6. fibre boundaries are obtained by divisorial pullback. -/
noncomputable def FamilyMemberPred {Obj Base Cls Div Z GP FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData)
    (fam : FamilyData Obj Base Cls Div Z GP FIdx) : Prop :=
  G.IsLocallyStableFamily fam.carrier fam.B ∧
    (G.IsRelativeMumfordDiv fam.M ∧ fam.B = Ξ.c • fam.M) ∧
    G.IsMCl fam.A ∧
    G.IsGloballyQCartierKB fam.carrier fam.B ∧
    (∀ s ∈ fam.geomPts, PolarisedMinimalMember G Ξ (fam.fibreModel s)) ∧
    (∀ s ∈ fam.geomPts, G.IsDivPullback fam.B (fam.fibreModel s).B)

theorem FamilyMemberPred.boundary_eq_smul {Obj Base Cls Div Z GP FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData}
    {fam : FamilyData Obj Base Cls Div Z GP FIdx}
    (h : FamilyMemberPred G Ξ fam) : fam.B = Ξ.c • fam.M :=
  h.2.1.2

theorem FamilyMemberPred.fibres_mem {Obj Base Cls Div Z GP FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData}
    {fam : FamilyData Obj Base Cls Div Z GP FIdx}
    (h : FamilyMemberPred G Ξ fam) :
    ∀ s ∈ fam.geomPts, PolarisedMinimalMember G Ξ (fam.fibreModel s) :=
  h.2.2.2.2.1

/-- Bundled family of `(d, Φ_c, Γ, σ)`-polarised minimal models `(X, B), A → S`
carrying its `FamilyMemberPred` certificate. -/
structure PolarisedFamily (Obj Base Cls Div Z GP FIdx : Type*)
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData) where
  family : FamilyData Obj Base Cls Div Z GP FIdx
  member : FamilyMemberPred G Ξ family

theorem PolarisedFamily.boundary_eq_base_smul {Obj Base Cls Div Z GP FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData}
    (pf : PolarisedFamily Obj Base Cls Div Z GP FIdx G Ξ) :
    pf.family.B = Ξ.c • pf.family.M :=
  pf.member.boundary_eq_smul

/-- Raw isomorphism pullback data on boundary divisors and divisor classes. -/
structure FamilyIsomorphism (Div Cls : Type*) where
  pullB : Div → Div
  pullA : Cls → Cls

/-- An isomorphism of families preserves the boundary `B` and class `A` (line 805):
`pullB B' = B` and `pullA A' = A`. -/
noncomputable def FamilyIsoPreserving {Div Cls : Type*} (e : FamilyIsomorphism Div Cls)
    (B B' : Div) (A A' : Cls) : Prop :=
  e.pullB B' = B ∧ e.pullA A' = A

noncomputable def FamilyIsomorphism.id (Div Cls : Type*) : FamilyIsomorphism Div Cls :=
  ⟨fun b => b, fun a => a⟩

/-- Pullback composition: `(e₁.comp e₂)` first pulls back along `e₂` then along `e₁`. -/
noncomputable def FamilyIsomorphism.comp {Div Cls : Type*} (e₁ e₂ : FamilyIsomorphism Div Cls) :
    FamilyIsomorphism Div Cls :=
  ⟨fun b => e₁.pullB (e₂.pullB b), fun a => e₁.pullA (e₂.pullA a)⟩

theorem familyIsoPreserving_id {Div Cls : Type*} (B : Div) (A : Cls) :
    FamilyIsoPreserving (FamilyIsomorphism.id Div Cls) B B A A :=
  ⟨rfl, rfl⟩

theorem familyIsoPreserving_comp {Div Cls : Type*}
    {e₁ e₂ : FamilyIsomorphism Div Cls} {B₁ B₂ B₃ : Div} {A₁ A₂ A₃ : Cls}
    (h₁ : FamilyIsoPreserving e₁ B₁ B₂ A₁ A₂) (h₂ : FamilyIsoPreserving e₂ B₂ B₃ A₂ A₃) :
    FamilyIsoPreserving (e₁.comp e₂) B₁ B₃ A₁ A₃ := by
  rcases h₁ with ⟨hB1, hA1⟩
  rcases h₂ with ⟨hB2, hA2⟩
  constructor
  · change e₁.pullB (e₂.pullB B₃) = B₁
    rw [hB2, hB1]
  · change e₁.pullA (e₂.pullA A₃) = A₁
    rw [hA2, hA1]

/-- Subfunctor `𝔉 ⊆ 𝔉_slc` (lines 818–824): a membership predicate contained in `ambient`,
a base-change pullback operation, and closure of `mem` under pullback along every `g : BaseMor`. -/
structure Subfunctor (Fam BaseMor : Type*) (ambient : Fam → Prop) where
  mem : Fam → Prop
  mem_le : ∀ F, mem F → ambient F
  pullback : BaseMor → Fam → Fam
  pullback_closed : ∀ (g : BaseMor) (F : Fam), mem F → mem (pullback g F)

theorem Subfunctor.pullback_mem {Fam BaseMor : Type*} {ambient : Fam → Prop}
    (s : Subfunctor Fam BaseMor ambient) (g : BaseMor) (F : Fam) (h : s.mem F) :
    s.mem (s.pullback g F) :=
  s.pullback_closed g F h

theorem Subfunctor.iter_pullback_mem {Fam BaseMor : Type*} {ambient : Fam → Prop}
    (s : Subfunctor Fam BaseMor ambient) (g₁ g₂ : BaseMor) (F : Fam) (h : s.mem F) :
    s.mem (s.pullback g₁ (s.pullback g₂ F)) :=
  s.pullback_closed g₁ _ (s.pullback_closed g₂ F h)

/-- Intersection of two subfunctors sharing the same base-change pullback operation. -/
noncomputable def subfunctorInter {Fam BaseMor : Type*} {ambient : Fam → Prop}
    (s₁ s₂ : Subfunctor Fam BaseMor ambient) (hpull : s₂.pullback = s₁.pullback) :
    Subfunctor Fam BaseMor ambient where
  mem F := s₁.mem F ∧ s₂.mem F
  mem_le F h := s₁.mem_le F h.1
  pullback := s₁.pullback
  pullback_closed g F h := by
    refine ⟨s₁.pullback_closed g F h.1, ?_⟩
    rw [← hpull]
    exact s₂.pullback_closed g F h.2

theorem subfunctorInter_mem_iff {Fam BaseMor : Type*} {ambient : Fam → Prop}
    (s₁ s₂ : Subfunctor Fam BaseMor ambient) (hpull : s₂.pullback = s₁.pullback) (F : Fam) :
    (subfunctorInter s₁ s₂ hpull).mem F ↔ (s₁.mem F ∧ s₂.mem F) :=
  Iff.rfl

/-- Geometric-fibre `lc` membership predicate for a subfunctor of `𝔉_slc` (lines 831–837). -/
noncomputable def LCFamilyMem {Obj Base Cls Div Z GP FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData)
    (fam : FamilyData Obj Base Cls Div Z GP FIdx) : Prop :=
  FamilyMemberPred G Ξ fam ∧
    ∀ s ∈ fam.geomPts, G.IsLC (fam.fibreModel s).carrier (fam.fibreModel s).B

/-- Geometric-fibre `klt` membership predicate for a subfunctor of `𝔉_slc` (lines 831–837). -/
noncomputable def KltFamilyMem {Obj Base Cls Div Z GP FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData)
    (fam : FamilyData Obj Base Cls Div Z GP FIdx) : Prop :=
  FamilyMemberPred G Ξ fam ∧
    ∀ s ∈ fam.geomPts, G.IsKlt (fam.fibreModel s).carrier (fam.fibreModel s).B

/-- `klt` families form a subset of `lc` families, using `G.lc_of_klt` on geometric fibres. -/
theorem KltFamilyMem.toLC {Obj Base Cls Div Z GP FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData}
    {fam : FamilyData Obj Base Cls Div Z GP FIdx}
    (h : KltFamilyMem G Ξ fam) : LCFamilyMem G Ξ fam := by
  rcases h with ⟨hfam, hklt⟩
  refine ⟨hfam, ?_⟩
  intro s hs
  exact G.lc_of_klt _ _ (hklt s hs)

/-- The `lc` subfunctor `𝔉_lc(d, Φ_c, Γ, σ)` (lines 831–837). -/
noncomputable def subfunctorLC {Obj Base Cls Div Z GP FIdx BaseMor : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData)
    (pull : BaseMor → FamilyData Obj Base Cls Div Z GP FIdx →
      FamilyData Obj Base Cls Div Z GP FIdx)
    (ham_pull : ∀ (g : BaseMor) (fam), FamilyMemberPred G Ξ fam → FamilyMemberPred G Ξ (pull g fam))
    (hlc_pull : ∀ (g : BaseMor) (fam),
      (∀ s ∈ fam.geomPts, G.IsLC (fam.fibreModel s).carrier (fam.fibreModel s).B) →
      (∀ s ∈ (pull g fam).geomPts,
        G.IsLC ((pull g fam).fibreModel s).carrier ((pull g fam).fibreModel s).B)) :
    Subfunctor (FamilyData Obj Base Cls Div Z GP FIdx) BaseMor (FamilyMemberPred G Ξ) where
  mem := LCFamilyMem G Ξ
  mem_le _ h := h.1
  pullback := pull
  pullback_closed g fam h := ⟨ham_pull g fam h.1, hlc_pull g fam h.2⟩

/-- The `klt` subfunctor `𝔉_klt(d, Φ_c, Γ, σ)` (lines 831–837). -/
noncomputable def subfunctorKlt {Obj Base Cls Div Z GP FIdx BaseMor : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData)
    (pull : BaseMor → FamilyData Obj Base Cls Div Z GP FIdx →
      FamilyData Obj Base Cls Div Z GP FIdx)
    (ham_pull : ∀ (g : BaseMor) (fam), FamilyMemberPred G Ξ fam → FamilyMemberPred G Ξ (pull g fam))
    (hklt_pull : ∀ (g : BaseMor) (fam),
      (∀ s ∈ fam.geomPts, G.IsKlt (fam.fibreModel s).carrier (fam.fibreModel s).B) →
      (∀ s ∈ (pull g fam).geomPts,
        G.IsKlt ((pull g fam).fibreModel s).carrier ((pull g fam).fibreModel s).B)) :
    Subfunctor (FamilyData Obj Base Cls Div Z GP FIdx) BaseMor (FamilyMemberPred G Ξ) where
  mem := KltFamilyMem G Ξ
  mem_le _ h := h.1
  pullback := pull
  pullback_closed g fam h := ⟨ham_pull g fam h.1, hklt_pull g fam h.2⟩

theorem subfunctorLC_mem_iff {Obj Base Cls Div Z GP FIdx BaseMor : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData)
    (pull : BaseMor → FamilyData Obj Base Cls Div Z GP FIdx →
      FamilyData Obj Base Cls Div Z GP FIdx)
    (ham_pull : ∀ (g : BaseMor) (fam), FamilyMemberPred G Ξ fam → FamilyMemberPred G Ξ (pull g fam))
    (hlc_pull : ∀ (g : BaseMor) (fam),
      (∀ s ∈ fam.geomPts, G.IsLC (fam.fibreModel s).carrier (fam.fibreModel s).B) →
      (∀ s ∈ (pull g fam).geomPts,
        G.IsLC ((pull g fam).fibreModel s).carrier ((pull g fam).fibreModel s).B))
    (fam : FamilyData Obj Base Cls Div Z GP FIdx) :
    (subfunctorLC G Ξ pull ham_pull hlc_pull).mem fam ↔ LCFamilyMem G Ξ fam :=
  Iff.rfl

theorem subfunctorKlt_mem_iff {Obj Base Cls Div Z GP FIdx BaseMor : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData)
    (pull : BaseMor → FamilyData Obj Base Cls Div Z GP FIdx →
      FamilyData Obj Base Cls Div Z GP FIdx)
    (ham_pull : ∀ (g : BaseMor) (fam), FamilyMemberPred G Ξ fam → FamilyMemberPred G Ξ (pull g fam))
    (hklt_pull : ∀ (g : BaseMor) (fam),
      (∀ s ∈ fam.geomPts, G.IsKlt (fam.fibreModel s).carrier (fam.fibreModel s).B) →
      (∀ s ∈ (pull g fam).geomPts,
        G.IsKlt ((pull g fam).fibreModel s).carrier ((pull g fam).fibreModel s).B))
    (fam : FamilyData Obj Base Cls Div Z GP FIdx) :
    (subfunctorKlt G Ξ pull ham_pull hklt_pull).mem fam ↔ KltFamilyMem G Ξ fam :=
  Iff.rfl

/-! ### Concrete non-trivial rational small-model witness

We interpret `Obj = ℚ` as a discrepancy/boundary coordinate in `[-1, 1]` (or `[0, 1]` for local
stability), `Div`/`Cls` elements as divisor/class degrees or integral coefficients, and `Z`
as a contraction target coordinate. All predicates below are genuine inequalities, integer
representation statements or pullback equations — none is constantly true. -/

noncomputable def toyProjSLC (x b : ℚ) (d : ℕ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ b ∧ 0 < d
noncomputable def toySLCPair (x b : ℚ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ b
noncomputable def toySemiample (div z : ℚ) : Prop := 0 ≤ div ∧ 0 ≤ z
noncomputable def toyQCIntMum (a : ℚ) : Prop := 0 ≤ a ∧ ∃ n : ℕ, a = (n : ℚ)
noncomputable def toyMCl (a : ℚ) : Prop := 0 ≤ a
noncomputable def toyAmpleOver (a z : ℚ) : Prop := 0 < a ∧ 0 ≤ z
noncomputable def toyDivAmpleOver (div z : ℚ) : Prop := 0 < div ∧ 0 ≤ z
noncomputable def toyRelMumDiv (div : ℚ) : Prop := ∃ n : ℕ, div = (n : ℚ)
noncomputable def toyLocStable (x b : ℚ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ b
noncomputable def toyGlobQCart (x b : ℚ) : Prop := 0 ≤ x ∧ 0 ≤ b
noncomputable def toyLC (x b : ℚ) : Prop := -1 ≤ x ∧ 0 ≤ b
noncomputable def toyKlt (x b : ℚ) : Prop := -1 < x ∧ 0 < b
noncomputable def toyEffDiv (div : ℚ) : Prop := 0 ≤ div
noncomputable def toyDivPull (b b' : ℚ) : Prop := b' = b

theorem toy_lc_of_klt : ∀ (x b : ℚ), toyKlt x b → toyLC x b := by
  intro x b h
  exact ⟨le_of_lt h.1, le_of_lt h.2⟩

/-- Concrete `GeometryTheory` on `ℚ` with non-trivial arithmetic predicates. -/
noncomputable def toyGeometryTheory : GeometryTheory ℚ ℚ ℚ ℚ where
  IsProjConnectedSLC := toyProjSLC
  IsSLCPair := toySLCPair
  IsSemiampleContraction := toySemiample
  IsQCartierIntegralMumford := toyQCIntMum
  IsMCl := toyMCl
  IsAmpleOver := toyAmpleOver
  IsDivAmpleOver := toyDivAmpleOver
  IsRelativeMumfordDiv := toyRelMumDiv
  IsLocallyStableFamily := toyLocStable
  IsGloballyQCartierKB := toyGlobQCart
  IsLC := toyLC
  IsKlt := toyKlt
  IsEffectiveDiv := toyEffDiv
  IsDivPullback := toyDivPull
  lc_of_klt := toy_lc_of_klt

/-- Non-degeneracy witness: `toyLC` is false at negative boundary coefficient `-1`. -/
theorem toyLC_not_everywhere_true : ¬ toyLC (0 : ℚ) (-1 : ℚ) := by
  intro h
  have h2 : (0 : ℚ) ≤ -1 := h.2
  linarith

/-- Non-degeneracy witness: `toyKlt` is false at boundary coefficient `0`. -/
theorem toyKlt_not_everywhere_true : ¬ toyKlt (0 : ℚ) (0 : ℚ) := by
  intro h
  have h2 : (0 : ℚ) < 0 := h.2
  linarith

noncomputable def toyBcoeffs : Set ℚ := {2}
noncomputable def toyDcoeffs : Set ℚ := {2}
noncomputable def toyFibres : Finset ℕ := {0}
noncomputable def toyVolF : ℕ → ℚ := fun _ => 1
noncomputable def toyFibreDim : ℕ → ℕ := fun _ => 0
noncomputable def toyGeomPts : Set ℕ := {0}

/-- Concrete polarised model data with `dim X = 1`, `B` coefficient set `{2} ⊂ Φ_2`, `volF = 1`. -/
noncomputable def toyModelData : ModelData ℚ ℚ ℚ ℚ ℕ where
  carrier := (1 / 2 : ℚ)
  dimX := 1
  KX := 0
  B := 2
  D := 2
  Bcoeffs := toyBcoeffs
  Dcoeffs := toyDcoeffs
  Ztarget := 1
  A := 1
  generalFibres := toyFibres
  volF := toyVolF
  fibreDim := toyFibreDim
  volPoly := targetPoly 1 1
  volGlobal := 1

theorem toyModelData_member :
    PolarisedMinimalMember toyGeometryTheory sourceDataTwo toyModelData := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, rfl⟩
    change (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) ≤ 1 ∧ (0 : ℚ) ≤ 2 ∧ (0 : ℕ) < 1
    norm_num
  · intro q hq
    have hq2 : q = (2 : ℚ) := Set.mem_singleton_iff.mp hq
    rw [hq2]
    exact mem_coeffSet_self 2
  · change (0 : ℚ) ≤ 0 + 2 ∧ (0 : ℚ) ≤ 1
    norm_num
  · refine ⟨?_, ?_⟩
    · change (0 : ℚ) ≤ 1 ∧ ∃ n : ℕ, (1 : ℚ) = (n : ℚ)
      exact ⟨by norm_num, 1, by norm_num⟩
    · change (0 : ℚ) < 1 ∧ (0 : ℚ) ≤ 1
      norm_num
  · intro i _hi
    change (1 : ℚ) ∈ ({1} : Finset ℚ)
    exact Finset.mem_singleton.mpr rfl
  · refine ⟨1, by norm_num, ?_⟩
    intro t _ht
    rfl

/-- Non-vacuous verification of the zero-dimensional fibre convention (`fibreDim i = 0` and
`volF i = 1` hold simultaneously). -/
theorem toyModelData_zero_dim_conv : ZeroDimFibreConvention toyModelData := by
  intro i _hi _hdim
  rfl

theorem toyModelData_zero_dim_fibre_exists :
    ∃ i ∈ toyModelData.generalFibres, toyModelData.fibreDim i = 0 ∧ toyModelData.volF i = 1 := by
  refine ⟨0, ?_, rfl, rfl⟩
  change (0 : ℕ) ∈ ({0} : Finset ℕ)
  exact Finset.mem_singleton.mpr rfl

/-- Bundled polarised minimal model value in the concrete small model. -/
noncomputable def toyPolarisedMinimalModel :
    PolarisedMinimalModel ℕ toyGeometryTheory sourceDataTwo where
  model := toyModelData
  member := toyModelData_member
  zero_fibre_conv := toyModelData_zero_dim_conv

/-- Toy model with `K_X + B = 0` (`KX = -2`, `B = 2`) for the Calabi–Yau volume corollaries. -/
noncomputable def toyModelCY : ModelData ℚ ℚ ℚ ℚ ℕ := { toyModelData with KX := -2 }

theorem toyModelCY_hCY : toyModelCY.KX + toyModelCY.B = 0 := by
  change (-2 : ℚ) + 2 = 0
  norm_num

theorem toyModelCY_member :
    PolarisedMinimalMember toyGeometryTheory sourceDataTwo toyModelCY := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, rfl⟩
    change (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) ≤ 1 ∧ (0 : ℚ) ≤ 2 ∧ (0 : ℕ) < 1
    norm_num
  · intro q hq
    have hq2 : q = (2 : ℚ) := Set.mem_singleton_iff.mp hq
    rw [hq2]
    exact mem_coeffSet_self 2
  · change (0 : ℚ) ≤ -2 + 2 ∧ (0 : ℚ) ≤ 1
    norm_num
  · refine ⟨?_, ?_⟩
    · change (0 : ℚ) ≤ 1 ∧ ∃ n : ℕ, (1 : ℚ) = (n : ℚ)
      exact ⟨by norm_num, 1, by norm_num⟩
    · change (0 : ℚ) < 1 ∧ (0 : ℚ) ≤ 1
      norm_num
  · intro i _hi
    change (1 : ℚ) ∈ ({1} : Finset ℚ)
    exact Finset.mem_singleton.mpr rfl
  · refine ⟨1, by norm_num, ?_⟩
    intro t _ht
    rfl

/-- Satisfiability witness for lines 776–777 in the toy model with `K_X + B = 0` and `v = 1 ∈ Γ`:
`vol(A) = 1`, `vol(A) ∈ Γ`, `σ(t) = t = 1 · t^1` for all small positive `t`. -/
theorem toy_CY_volume_conclusions :
    toyModelCY.volGlobal = 1 ∧ toyModelCY.volGlobal ∈ sourceDataTwo.Gamma ∧
      sourceDataTwo.sigma = targetPoly sourceDataTwo.d 1 ∧
      ∀ t : ℚ, 0 < t → 0 < sourceDataTwo.sigma.eval t := by
  have hmem_unit : (1 : ℚ) ∈ sourceDataTwo.Gamma := by
    change (1 : ℚ) ∈ ({1} : Finset ℚ)
    exact Finset.mem_singleton.mpr rfl
  have hvp : toyModelCY.volPoly = targetPoly sourceDataTwo.d toyModelCY.volGlobal := rfl
  have hres := cy_vol_mem_Gamma_and_sigma toyModelCY_member toyModelCY_hCY
    (by rfl : toyModelCY.volPoly = targetPoly sourceDataTwo.d 1) hmem_unit hvp
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.2.2⟩

/-- Concrete family data over `base = 0` with constant toy fibre `toyModelData`. -/
noncomputable def toyFamilyData : FamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ where
  carrier := (1 / 2 : ℚ)
  base := 0
  B := 2
  M := 1
  A := 1
  geomPts := toyGeomPts
  fibreModel := fun _ => toyModelData

theorem toyFamilyMember :
    FamilyMemberPred toyGeometryTheory sourceDataTwo toyFamilyData := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) ≤ 1 ∧ (0 : ℚ) ≤ 2
    norm_num
  · refine ⟨?_, ?_⟩
    · change ∃ n : ℕ, (1 : ℚ) = (n : ℚ)
      exact ⟨1, by norm_num⟩
    · change (2 : ℚ) = (2 : ℚ) • (1 : ℚ)
      rw [smul_eq_mul]
      norm_num
  · change (0 : ℚ) ≤ 1
    norm_num
  · change (0 : ℚ) ≤ 1 / 2 ∧ (0 : ℚ) ≤ 2
    norm_num
  · intro s _hs
    exact toyModelData_member
  · intro s _hs
    change (2 : ℚ) = 2
    rfl

/-- Bundled `PolarisedFamily` value in the concrete small model. -/
noncomputable def toyPolarisedFamily :
    PolarisedFamily ℚ ℚ ℚ ℚ ℚ ℕ ℕ toyGeometryTheory sourceDataTwo where
  family := toyFamilyData
  member := toyFamilyMember

theorem toyPolarisedFamily_boundary :
    toyPolarisedFamily.family.B = sourceDataTwo.c • toyPolarisedFamily.family.M :=
  toyPolarisedFamily.boundary_eq_base_smul

/-- Identity isomorphism witness preserving `B` and `A` on `toyFamilyData`. -/
noncomputable def toyFamilyIsomorphism : FamilyIsomorphism ℚ ℚ :=
  FamilyIsomorphism.id ℚ ℚ

theorem toyFamilyIsoPreserving :
    FamilyIsoPreserving toyFamilyIsomorphism toyFamilyData.B toyFamilyData.B
      toyFamilyData.A toyFamilyData.A :=
  familyIsoPreserving_id _ _

/-- Concrete `lc` subfunctor value on the toy model (identity base-change pullback). -/
noncomputable def toyLCSubfunctor :
    Subfunctor (FamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ) ℚ
      (FamilyMemberPred toyGeometryTheory sourceDataTwo) :=
  subfunctorLC toyGeometryTheory sourceDataTwo (fun _ fam => fam)
    (fun _ _ h => h) (fun _ _ h => h)

/-- Concrete `klt` subfunctor value on the toy model (identity base-change pullback). -/
noncomputable def toyKltSubfunctor :
    Subfunctor (FamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ) ℚ
      (FamilyMemberPred toyGeometryTheory sourceDataTwo) :=
  subfunctorKlt toyGeometryTheory sourceDataTwo (fun _ fam => fam)
    (fun _ _ h => h) (fun _ _ h => h)

theorem toyKltFamilyMem : KltFamilyMem toyGeometryTheory sourceDataTwo toyFamilyData := by
  refine ⟨toyFamilyMember, ?_⟩
  intro s _hs
  change (-1 : ℚ) < 1 / 2 ∧ (0 : ℚ) < 2
  norm_num

theorem toyLCFamilyMem : LCFamilyMem toyGeometryTheory sourceDataTwo toyFamilyData :=
  KltFamilyMem.toLC toyKltFamilyMem

theorem toyKltSubfunctor_mem : toyKltSubfunctor.mem toyFamilyData :=
  toyKltFamilyMem

theorem toyLCSubfunctor_mem : toyLCSubfunctor.mem toyFamilyData :=
  toyLCFamilyMem

theorem toyKltSubfunctor_mem_le_ambient :
    FamilyMemberPred toyGeometryTheory sourceDataTwo toyFamilyData :=
  toyKltSubfunctor.mem_le toyFamilyData toyKltSubfunctor_mem

/-- Subfunctor intersection witness on the toy family (`lc` intersected with `klt`). -/
noncomputable def toyInterSubfunctor :
    Subfunctor (FamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ) ℚ
      (FamilyMemberPred toyGeometryTheory sourceDataTwo) :=
  subfunctorInter toyLCSubfunctor toyKltSubfunctor rfl

theorem toyInterSubfunctor_mem : toyInterSubfunctor.mem toyFamilyData :=
  ⟨toyLCSubfunctor_mem, toyKltSubfunctor_mem⟩

end TargetCore
end Papers.arxiv_2612_25799
