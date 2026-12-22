module
public import Mathlib
public import Papers.arxiv_2612_25799.TargetCoreData
public import Papers.arxiv_2612_25799.TargetCoreVolume
public import Papers.arxiv_2612_25799.TargetCoreModels

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace TargetCore

/-- Membership conditions of a stable minimal model `(X, B), D` (paper lines 938–946):
1. `(X, B)` is a projective connected slc pair;
2. `D` is an effective `ℚ`-divisor (`D ≥ 0`, encoded by nonnegative `Dcoeffs`);
3. `K_X + B` is semi-ample, defining a contraction to `Ztarget`;
4. `D` is ample over `Z` (`Ztarget`);
5. `(X, B + t • D)` is slc for `0 < t ≪ 1` (`∃ ε > 0, ∀ t ∈ Ioo 0 ε, ...`). -/
noncomputable def StableMinimalModelMember {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (m : ModelData Obj Cls Div Z FIdx) : Prop :=
  G.IsProjConnectedSLC m.carrier m.B m.dimX ∧
    (∀ q ∈ m.Dcoeffs, 0 ≤ q) ∧
    G.IsSemiampleContraction (m.KX + m.B) m.Ztarget ∧
    G.IsDivAmpleOver m.D m.Ztarget ∧
    (∃ ε : ℚ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, G.IsSLCPair m.carrier (m.B + t • m.D))

theorem StableMinimalModelMember.proj_slc {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    {G : GeometryTheory Obj Cls Div Z} {m : ModelData Obj Cls Div Z FIdx}
    (h : StableMinimalModelMember G m) : G.IsProjConnectedSLC m.carrier m.B m.dimX :=
  h.1

theorem StableMinimalModelMember.effective_coeffs {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    {G : GeometryTheory Obj Cls Div Z} {m : ModelData Obj Cls Div Z FIdx}
    (h : StableMinimalModelMember G m) : ∀ q ∈ m.Dcoeffs, 0 ≤ q :=
  h.2.1

theorem StableMinimalModelMember.semiample {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    {G : GeometryTheory Obj Cls Div Z} {m : ModelData Obj Cls Div Z FIdx}
    (h : StableMinimalModelMember G m) : G.IsSemiampleContraction (m.KX + m.B) m.Ztarget :=
  h.2.2.1

theorem StableMinimalModelMember.ample_over {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    {G : GeometryTheory Obj Cls Div Z} {m : ModelData Obj Cls Div Z FIdx}
    (h : StableMinimalModelMember G m) : G.IsDivAmpleOver m.D m.Ztarget :=
  h.2.2.2.1

theorem StableMinimalModelMember.slc_small_t {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    {G : GeometryTheory Obj Cls Div Z} {m : ModelData Obj Cls Div Z FIdx}
    (h : StableMinimalModelMember G m) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, G.IsSLCPair m.carrier (m.B + t • m.D) :=
  h.2.2.2.2

/-- `Ξ`-stable minimal model member conditions parameterized by the four numerical parameters
`(d, Φ_{cPhi}, Γ, σ)` (lines 952–959). Separating `cPhi` from `cB` allows reusing the condition
for both `Φ_c` and `Φ_{c'}` (line 1030). -/
noncomputable def XiStableModelMemberFor {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (d : ℕ) (cPhi : ℚ) (Gamma : Finset ℚ)
    (sigma : Polynomial ℚ) (m : ModelData Obj Cls Div Z FIdx) : Prop :=
  StableMinimalModelMember G m ∧
    m.dimX = d ∧
    (∀ q ∈ m.Bcoeffs, q ∈ coeffSet cPhi) ∧
    (∀ q ∈ m.Dcoeffs, q ∈ coeffSet cPhi) ∧
    (∀ i ∈ m.generalFibres, m.volF i ∈ Gamma) ∧
    (∃ ε : ℚ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, m.volPoly.eval t = sigma.eval t)

/-- A `Ξ`-stable minimal model for numerical data `Ξ = (d, Φ_c, Γ, σ)` (lines 948–959). -/
noncomputable def XiStableMinimalModelMember {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData)
    (m : ModelData Obj Cls Div Z FIdx) : Prop :=
  XiStableModelMemberFor G Ξ.d Ξ.c Ξ.Gamma Ξ.sigma m

theorem XiStableMinimalModelMember_eq_for {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData)
    (m : ModelData Obj Cls Div Z FIdx) :
    XiStableMinimalModelMember G Ξ m ↔
      XiStableModelMemberFor G Ξ.d Ξ.c Ξ.Gamma Ξ.sigma m :=
  Iff.rfl

/-- If `Φ_{c₁} ⊆ Φ_{c₂}`, a `(d, Φ_{c₁}, Γ, σ)`-stable minimal model is also
`(d, Φ_{c₂}, Γ, σ)`-stable. Pure set-monotonicity in the coefficient monoid parameter. -/
theorem XiStableModelMemberFor_of_coeffSet_subset {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    {G : GeometryTheory Obj Cls Div Z} {d : ℕ} {c1 c2 : ℚ} {Gamma : Finset ℚ}
    {sigma : Polynomial ℚ} {m : ModelData Obj Cls Div Z FIdx}
    (h : XiStableModelMemberFor G d c1 Gamma sigma m)
    (hsub : coeffSet c1 ⊆ coeffSet c2) :
    XiStableModelMemberFor G d c2 Gamma sigma m := by
  rcases h with ⟨hSM, hdim, hB, hD, hvol, hpoly⟩
  refine ⟨hSM, hdim, ?_, ?_, hvol, hpoly⟩
  · intro q hq
    exact hsub (hB q hq)
  · intro q hq
    exact hsub (hD q hq)

/-- Coefficient monoid transport along `c₁ = k · cp` (`k : ℕ`): `Φ_{c₁} ⊆ Φ_{cp}` carries
`XiStableModelMemberFor` from `c₁` to `cp`. -/
theorem XiStableModelMemberFor_of_nat_mul {Obj Cls Div Z FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    {G : GeometryTheory Obj Cls Div Z} {d k : ℕ} {c1 cp : ℚ} {Gamma : Finset ℚ}
    {sigma : Polynomial ℚ} {md : ModelData Obj Cls Div Z FIdx}
    (h : XiStableModelMemberFor G d c1 Gamma sigma md)
    (hcm : c1 = (k : ℚ) * cp) :
    XiStableModelMemberFor G d cp Gamma sigma md :=
  XiStableModelMemberFor_of_coeffSet_subset h (coeffSet_subset_of_nat_mul hcm)

/-- Numerical parameters for `𝔖_slc(d, Φ_{cPhi}, Γ, σ)` together with the scalar parameters
`cB`, `cD` in the Mumford representations `B = cB • M`, `D = cD • N` (lines 966–968). -/
structure StableModuliData where
  d : ℕ
  cPhi : ℚ
  cB : ℚ
  cD : ℚ
  Gamma : Finset ℚ
  sigma : Polynomial ℚ

/-- Parameters of `𝔖_slc(Ξ)` for `Ξ = (d, Φ_c, Γ, σ)` (lines 948–950, 967, 978–979). -/
noncomputable def StableModuliData.ofNumericalData (Ξ : NumericalData) : StableModuliData where
  d := Ξ.d
  cPhi := Ξ.c
  cB := Ξ.c
  cD := Ξ.c
  Gamma := Ξ.Gamma
  sigma := Ξ.sigma

/-- Parameters of `S_{Ξ'} := 𝔖_slc(d, Φ_{c'}, Γ', σ')` (lines 1019–1030). -/
noncomputable def S_XiPrime_ModuliData (Ξ' : TargetNumericalData) : StableModuliData where
  d := Ξ'.d
  cPhi := Ξ'.cp
  cB := Ξ'.cp
  cD := Ξ'.cp
  Gamma := Ξ'.Gamma'
  sigma := Ξ'.sigma'

/-- Raw data of a family of stable minimal models `(X, B), D → S` (lines 961–968). -/
structure StableFamilyData (Obj Base Cls Div Z GP FIdx : Type*) where
  carrier : Obj
  base : Base
  B : Div
  D : Div
  M : Div
  N : Div
  geomPts : Set GP
  fibreModel : GP → ModelData Obj Cls Div Z FIdx

/-- Membership condition of `𝔖_slc` family over parameter data `P` (lines 966–975):
`M, N` relative Mumford divisors with `B = cB • M`, `D = cD • N`, `B, D` effective,
`(X, B + t • D) → S` locally stable for every sufficiently small rational `t ≥ 0`
(exactly `t ∈ Set.Ico 0 ε`), and every geometric fibre a `Ξ`-stable minimal model. -/
noncomputable def SStableFamilyMem {Obj Base Cls Div Z GP FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (P : StableModuliData)
    (sf : StableFamilyData Obj Base Cls Div Z GP FIdx) : Prop :=
  (G.IsRelativeMumfordDiv sf.M ∧ sf.B = P.cB • sf.M) ∧
    (G.IsRelativeMumfordDiv sf.N ∧ sf.D = P.cD • sf.N) ∧
    (G.IsEffectiveDiv sf.B ∧ G.IsEffectiveDiv sf.D) ∧
    (∃ ε : ℚ, 0 < ε ∧ ∀ t ∈ Set.Ico 0 ε, G.IsLocallyStableFamily sf.carrier (sf.B + t • sf.D)) ∧
    (∀ s ∈ sf.geomPts, XiStableModelMemberFor G P.d P.cPhi P.Gamma P.sigma (sf.fibreModel s))

/-- Membership predicate of `𝔖_slc(Ξ)` (line 978). -/
noncomputable def S_Xi_Mem {Obj Base Cls Div Z GP FIdx : Type*} [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData)
    (sf : StableFamilyData Obj Base Cls Div Z GP FIdx) : Prop :=
  SStableFamilyMem G (StableModuliData.ofNumericalData Ξ) sf

/-- Membership predicate of `S_{Ξ'} := 𝔖_slc(d, Φ_{c'}, Γ', σ')` (lines 1026–1030). -/
noncomputable def S_XiPrime_Mem {Obj Base Cls Div Z GP FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ' : TargetNumericalData)
    (sf : StableFamilyData Obj Base Cls Div Z GP FIdx) : Prop :=
  SStableFamilyMem G (S_XiPrime_ModuliData Ξ') sf

theorem S_XiPrime_Mem_iff {Obj Base Cls Div Z GP FIdx : Type*} [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ' : TargetNumericalData)
    (sf : StableFamilyData Obj Base Cls Div Z GP FIdx) :
    S_XiPrime_Mem G Ξ' sf ↔ SStableFamilyMem G (S_XiPrime_ModuliData Ξ') sf :=
  Iff.rfl

/-- Parameters of the target stable family produced by a functorial divisor rule:
the rule retains the source boundary `B = Ξ.c • M` (line 1065) while `D = c' • N` (line 1040)
and geometric fibres satisfy the `S_{Ξ'}` conditions with `Φ_{c'}, Γ', σ'`. -/
noncomputable def SRuleTargetModuli (Ξ : NumericalData) (Ξ' : TargetNumericalData) :
    StableModuliData where
  d := Ξ'.d
  cPhi := Ξ'.cp
  cB := Ξ.c
  cD := Ξ'.cp
  Gamma := Ξ'.Gamma'
  sigma := Ξ'.sigma'

/-- A functorial divisor rule `𝔕` on a subfunctor `𝔉` with target data `Ξ'`
(paper lines 1000–1068). -/
structure FunctorialDivisorRule {Obj Base Cls Div Z GP FIdx : Type*}
    [AddCommGroup Div] [Module ℚ Div]
    (G : GeometryTheory Obj Cls Div Z) (Ξ : NumericalData) (Ξ' : TargetNumericalData)
    (Fam : Type*) (inF : Fam → Prop) (BaseMor : Type*) (Iso : Type*)
    (isoRel : Fam → Fam → Iso → Prop) (isoDivMap : Iso → Div → Div)
    (mkStable : Fam → Div → StableFamilyData Obj Base Cls Div Z GP FIdx) where
  /-- Source and target dimensions agree (`d` of `Ξ'` equals `d` of `Ξ`). -/
  hd : Ξ'.d = Ξ.d
  /-- Mumford divisor `N_{\mathfrak R}` assigned to each family (line 1040). -/
  Nout : Fam → Div
  /-- Base-change pullback of families along base morphisms (line 1051). -/
  pullFam : BaseMor → Fam → Fam
  /-- Divisorial pullback of divisors along base morphisms (lines 1056–1057). -/
  pullDiv : BaseMor → Div → Div
  /-- The source subfunctor `inF` is stable under base-change pullback (line 818–823). -/
  hInF_pull : ∀ (g : BaseMor) (fam : Fam), inF fam → inF (pullFam g fam)
  /-- Condition (1a): `N_{\mathfrak R}` is a relative Mumford divisor (line 1044). -/
  hMumford : ∀ fam, inF fam → G.IsRelativeMumfordDiv (Nout fam)
  /-- Condition (0): `D_{\mathfrak R} = c' N_{\mathfrak R} ≥ 0` is effective (lines 1003, 1040). -/
  hEffective : ∀ fam, inF fam → G.IsEffectiveDiv (Ξ'.cp • Nout fam)
  /-- Condition (1b): `(X, B), D_{\mathfrak R} → S` belongs to `𝔖_{Ξ'}(S)` (lines 1045–1048). -/
  hTargetS : ∀ fam, inF fam →
    SStableFamilyMem G (SRuleTargetModuli Ξ Ξ') (mkStable fam (Ξ'.cp • Nout fam))
  /-- Condition (2): every isomorphism of families carries `D_{\mathfrak R}` to `D_{\mathfrak R}`
  (lines 1049–1050). -/
  hIso : ∀ (fam fam' : Fam) (e : Iso), inF fam → isoRel fam fam' e →
    Ξ'.cp • Nout fam' = isoDivMap e (Ξ'.cp • Nout fam)
  /-- Condition (3): compatibility with base change `D_{\mathfrak R}(X_T) = D_{\mathfrak R}(X)_T`
  (lines 1051–1057). -/
  hBaseChange : ∀ (g : BaseMor) (fam : Fam), inF fam →
    Ξ'.cp • Nout (pullFam g fam) = pullDiv g (Ξ'.cp • Nout fam)

section RuleTheorems

variable {Obj Base Cls Div Z GP FIdx : Type*}
  [AddCommGroup Div] [Module ℚ Div]
  {G : GeometryTheory Obj Cls Div Z} {Ξ : NumericalData} {Ξ' : TargetNumericalData}
  {Fam : Type*} {inF : Fam → Prop} {BaseMor : Type*} {Iso : Type*}
  {isoRel : Fam → Fam → Iso → Prop} {isoDivMap : Iso → Div → Div}
  {mkStable : Fam → Div → StableFamilyData Obj Base Cls Div Z GP FIdx}

/-- Assigned divisor `D_{\mathfrak R}(X/S, B, A) = c' N_{\mathfrak R}` (line 1040).
Defining `Dout` directly as `Ξ'.cp • Nout` makes `D = c' N` hold definitionally. -/
noncomputable def FunctorialDivisorRule.Dout
    (R : FunctorialDivisorRule G Ξ Ξ' Fam inF BaseMor Iso isoRel isoDivMap mkStable)
    (fam : Fam) : Div :=
  Ξ'.cp • R.Nout fam

theorem FunctorialDivisorRule.Dout_eq
    (R : FunctorialDivisorRule G Ξ Ξ' Fam inF BaseMor Iso isoRel isoDivMap mkStable)
    (fam : Fam) : R.Dout fam = Ξ'.cp • R.Nout fam :=
  rfl

theorem FunctorialDivisorRule.Dout_effective
    (R : FunctorialDivisorRule G Ξ Ξ' Fam inF BaseMor Iso isoRel isoDivMap mkStable)
    (fam : Fam) (hfam : inF fam) : G.IsEffectiveDiv (R.Dout fam) :=
  R.hEffective fam hfam

theorem FunctorialDivisorRule.Nout_mumford
    (R : FunctorialDivisorRule G Ξ Ξ' Fam inF BaseMor Iso isoRel isoDivMap mkStable)
    (fam : Fam) (hfam : inF fam) : G.IsRelativeMumfordDiv (R.Nout fam) :=
  R.hMumford fam hfam

/-- Condition (1) restated for `R.Dout`: the output stable family belongs to the target functor. -/
theorem FunctorialDivisorRule.target_mem
    (R : FunctorialDivisorRule G Ξ Ξ' Fam inF BaseMor Iso isoRel isoDivMap mkStable)
    (fam : Fam) (hfam : inF fam) :
    SStableFamilyMem G (SRuleTargetModuli Ξ Ξ') (mkStable fam (R.Dout fam)) :=
  R.hTargetS fam hfam

/-- Condition (2) in `D_{\mathfrak R}` form: isomorphism invariance (line 1050). -/
theorem FunctorialDivisorRule.iso_invariant
    (R : FunctorialDivisorRule G Ξ Ξ' Fam inF BaseMor Iso isoRel isoDivMap mkStable)
    (fam fam' : Fam) (e : Iso) (hfam : inF fam) (he : isoRel fam fam' e) :
    R.Dout fam' = isoDivMap e (R.Dout fam) :=
  R.hIso fam fam' e hfam he

/-- Condition (3) in `D_{\mathfrak R}` form: base-change compatibility (lines 1053–1055). -/
theorem FunctorialDivisorRule.baseChange
    (R : FunctorialDivisorRule G Ξ Ξ' Fam inF BaseMor Iso isoRel isoDivMap mkStable)
    (g : BaseMor) (fam : Fam) (hfam : inF fam) :
    R.Dout (R.pullFam g fam) = R.pullDiv g (R.Dout fam) :=
  R.hBaseChange g fam hfam

/-- Compatibility of iterated base change `g` then `h` derived by chaining two base changes. -/
theorem FunctorialDivisorRule.baseChange_twice
    (R : FunctorialDivisorRule G Ξ Ξ' Fam inF BaseMor Iso isoRel isoDivMap mkStable)
    (g h : BaseMor) (fam : Fam) (hfam : inF fam) :
    R.Dout (R.pullFam h (R.pullFam g fam)) =
      R.pullDiv h (R.pullDiv g (R.Dout fam)) := by
  have hf1 : inF (R.pullFam g fam) := R.hInF_pull g fam hfam
  rw [R.baseChange h (R.pullFam g fam) hf1, R.baseChange g fam hfam]

/-- Base change along a composite morphism `comp g h` (first `g` then `h`), given the functorial
composition law of family pullback. -/
theorem FunctorialDivisorRule.baseChange_comp
    (R : FunctorialDivisorRule G Ξ Ξ' Fam inF BaseMor Iso isoRel isoDivMap mkStable)
    (comp : BaseMor → BaseMor → BaseMor)
    (hcompFam : ∀ (g h : BaseMor) (fam : Fam),
      R.pullFam (comp g h) fam = R.pullFam h (R.pullFam g fam))
    (g h : BaseMor) (fam : Fam) (hfam : inF fam) :
    R.Dout (R.pullFam (comp g h) fam) = R.pullDiv h (R.pullDiv g (R.Dout fam)) := by
  rw [hcompFam g h fam]
  exact R.baseChange_twice g h fam hfam

/-- Transitivity / composition of isomorphism invariance along two isomorphisms. -/
theorem FunctorialDivisorRule.iso_trans
    (R : FunctorialDivisorRule G Ξ Ξ' Fam inF BaseMor Iso isoRel isoDivMap mkStable)
    {fam fam' fam'' : Fam} {e₁ e₂ : Iso}
    (hfam : inF fam) (hfam' : inF fam') (he₁ : isoRel fam fam' e₁) (he₂ : isoRel fam' fam'' e₂) :
    R.Dout fam'' = isoDivMap e₂ (isoDivMap e₁ (R.Dout fam)) := by
  have h1 : R.Dout fam' = isoDivMap e₁ (R.Dout fam) := R.iso_invariant fam fam' e₁ hfam he₁
  have h2 : R.Dout fam'' = isoDivMap e₂ (R.Dout fam') := R.iso_invariant fam' fam'' e₂ hfam' he₂
  rw [h2, h1]

/-- The output divisor is uniquely determined by `N_R` (since `D_R = c' N_R`). -/
theorem FunctorialDivisorRule.Dout_determined_by_Nout
    (R₁ R₂ : FunctorialDivisorRule G Ξ Ξ' Fam inF BaseMor Iso isoRel isoDivMap mkStable)
    (hN : ∀ fam, R₁.Nout fam = R₂.Nout fam) (fam : Fam) :
    R₁.Dout fam = R₂.Dout fam := by
  change Ξ'.cp • R₁.Nout fam = Ξ'.cp • R₂.Nout fam
  rw [hN fam]

end RuleTheorems

/-! ### Non-empty concrete small-model witnesses for Rules and `S_{Ξ'}` -/

theorem toy_stable_minimal_member :
    StableMinimalModelMember toyGeometryTheory toyModelData := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) ≤ 1 ∧ (0 : ℚ) ≤ 2 ∧ (0 : ℕ) < 1
    norm_num
  · intro q hq
    have hq2 : q = (2 : ℚ) := Set.mem_singleton_iff.mp hq
    rw [hq2]
    norm_num
  · change (0 : ℚ) ≤ 0 + 2 ∧ (0 : ℚ) ≤ 1
    norm_num
  · change (0 : ℚ) < 2 ∧ (0 : ℚ) ≤ 1
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    intro t ht
    have ht0 : (0 : ℚ) < t := ht.1
    have htm : (0 : ℚ) ≤ t * 2 := mul_nonneg (le_of_lt ht0) (by norm_num)
    change (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) ≤ 1 ∧ 0 ≤ (2 + t * 2 : ℚ)
    exact ⟨by norm_num, by norm_num, by linarith⟩

/-- `toyModelData` is a `sourceDataTwo`-stable minimal model (lines 950–959). -/
theorem toy_xi_stable_minimal_member :
    XiStableMinimalModelMember toyGeometryTheory sourceDataTwo toyModelData := by
  refine ⟨toy_stable_minimal_member, rfl, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hq2 : q = (2 : ℚ) := Set.mem_singleton_iff.mp hq
    rw [hq2]
    exact mem_coeffSet_self 2
  · intro q hq
    have hq2 : q = (2 : ℚ) := Set.mem_singleton_iff.mp hq
    rw [hq2]
    exact mem_coeffSet_self 2
  · intro i _hi
    change (1 : ℚ) ∈ ({1} : Finset ℚ)
    exact Finset.mem_singleton.mpr rfl
  · refine ⟨1, by norm_num, ?_⟩
    intro t _ht
    rfl

/-- Subset `Φ_2 ⊆ Φ_1` from `2 = 2 · 1` (`m = 2`). -/
theorem coeffSet_two_subset_one : coeffSet (2 : ℚ) ⊆ coeffSet (1 : ℚ) :=
  coeffSet_subset_of_nat_mul (by norm_num : (2 : ℚ) = ((2 : ℕ) : ℚ) * (1 : ℚ))

/-- `toyModelData` also satisfies the `(1, Φ_1, {1}, targetPoly 1 1)` fibre condition. -/
theorem toy_xi_stable_for_one :
    XiStableModelMemberFor toyGeometryTheory 1 1 unitGamma (targetPoly 1 1) toyModelData :=
  XiStableModelMemberFor_of_coeffSet_subset toy_xi_stable_minimal_member coeffSet_two_subset_one

/-- Ratio witness `2 / 1 = 2 ∈ ℤ_{≥0}` for target data `Ξ'₀`. -/
theorem ratio_two_div_one :
    ∃ n : ℤ, 0 ≤ n ∧ (2 : ℚ) / (1 : ℚ) = (n : ℚ) := by
  refine ⟨2, by norm_num, ?_⟩
  norm_num

/-- Concrete target numerical data `Ξ'₀ = (1, Φ_1, {1}, targetPoly 1 1)` with source `c = 2`
and target `c' = 1`. -/
noncomputable def targetDataRule : TargetNumericalData where
  d := 1
  hd := by norm_num
  c := 2
  hc := by norm_num
  cp := 1
  hcp := by norm_num
  hratio := ratio_two_div_one
  Gamma' := unitGamma
  hGamma_pos' := unitGamma_pos
  sigma' := targetPoly 1 1

/-- Stable family data for `𝔖_slc(sourceDataTwo)`. -/
noncomputable def toyStableFamilyXi : StableFamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ where
  carrier := (1 / 2 : ℚ)
  base := 0
  B := 2
  D := 2
  M := 1
  N := 1
  geomPts := toyGeomPts
  fibreModel := fun _ => toyModelData

/-- Non-empty satisfiability witness for `𝔖_slc(Ξ)` membership (`S_Xi_Mem`). -/
theorem toy_S_Xi_Mem : S_Xi_Mem toyGeometryTheory sourceDataTwo toyStableFamilyXi := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change ∃ n : ℕ, (1 : ℚ) = (n : ℚ)
      exact ⟨1, by norm_num⟩
    · change (2 : ℚ) = (2 : ℚ) • (1 : ℚ)
      rw [smul_eq_mul]
      norm_num
  · refine ⟨?_, ?_⟩
    · change ∃ n : ℕ, (1 : ℚ) = (n : ℚ)
      exact ⟨1, by norm_num⟩
    · change (2 : ℚ) = (2 : ℚ) • (1 : ℚ)
      rw [smul_eq_mul]
      norm_num
  · refine ⟨?_, ?_⟩
    · change (0 : ℚ) ≤ 2
      norm_num
    · change (0 : ℚ) ≤ 2
      norm_num
  · refine ⟨1, by norm_num, ?_⟩
    intro t ht
    have ht0 : (0 : ℚ) ≤ t := ht.1
    have htm : (0 : ℚ) ≤ t * 2 := mul_nonneg ht0 (by norm_num)
    change (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) ≤ 1 ∧ 0 ≤ (2 + t * 2 : ℚ)
    exact ⟨by norm_num, by norm_num, by linarith⟩
  · intro s _hs
    exact toy_xi_stable_minimal_member

/-- Stable family data for standalone `S_{Ξ'₀} = 𝔖_slc(1, Φ_1, {1}, targetPoly 1 1)`. -/
noncomputable def toyStableFamilyXiPrime : StableFamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ where
  carrier := (1 / 2 : ℚ)
  base := 0
  B := 2
  D := 2
  M := 2
  N := 2
  geomPts := toyGeomPts
  fibreModel := fun _ => toyModelData

/-- Non-empty satisfiability witness for `S_{Ξ'}` (`S_XiPrime_Mem`, lines 1026–1030). -/
theorem toy_S_XiPrime_Mem :
    S_XiPrime_Mem toyGeometryTheory targetDataRule toyStableFamilyXiPrime := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change ∃ n : ℕ, (2 : ℚ) = (n : ℚ)
      exact ⟨2, by norm_num⟩
    · change (2 : ℚ) = (1 : ℚ) • (2 : ℚ)
      rw [smul_eq_mul]
      norm_num
  · refine ⟨?_, ?_⟩
    · change ∃ n : ℕ, (2 : ℚ) = (n : ℚ)
      exact ⟨2, by norm_num⟩
    · change (2 : ℚ) = (1 : ℚ) • (2 : ℚ)
      rw [smul_eq_mul]
      norm_num
  · refine ⟨?_, ?_⟩
    · change (0 : ℚ) ≤ 2
      norm_num
    · change (0 : ℚ) ≤ 2
      norm_num
  · refine ⟨1, by norm_num, ?_⟩
    intro t ht
    have ht0 : (0 : ℚ) ≤ t := ht.1
    have htm : (0 : ℚ) ≤ t * 2 := mul_nonneg ht0 (by norm_num)
    change (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) ≤ 1 ∧ 0 ≤ (2 + t * 2 : ℚ)
    exact ⟨by norm_num, by norm_num, by linarith⟩
  · intro s _hs
    exact toy_xi_stable_for_one

/-- Source subfunctor predicate on polarised families: families in `𝔉_slc(sourceDataTwo)`
whose geometric fibres are the model `toyModelData`. -/
noncomputable def toyRuleInF (fam : FamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ) : Prop :=
  FamilyMemberPred toyGeometryTheory sourceDataTwo fam ∧
    fam.fibreModel = (fun _ => toyModelData)

/-- Family assembly retaining `(X, B)` data and fibres from the polarised family and replacing
the polarisation class by `D` (`D_{\mathfrak R}`) with Mumford divisor `N = 1` (line 1065). -/
noncomputable def toyMkStable (fam : FamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ) (dval : ℚ) :
    StableFamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ where
  carrier := fam.carrier
  base := fam.base
  B := fam.B
  D := dval
  M := fam.M
  N := 1
  geomPts := fam.geomPts
  fibreModel := fam.fibreModel

theorem toyMkStable_target_mem (fam : FamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ) (hfam : toyRuleInF fam) :
    SStableFamilyMem toyGeometryTheory (SRuleTargetModuli sourceDataTwo targetDataRule)
      (toyMkStable fam (targetDataRule.cp • (1 : ℚ))) := by
  rcases hfam with ⟨hfamP, hfib⟩
  rcases hfamP with ⟨hLoc, hB, _hA, _hQ, _hfP, _hp⟩
  have hBnonneg : (0 : ℚ) ≤ fam.B := hLoc.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hB
  · refine ⟨?_, ?_⟩
    · change ∃ n : ℕ, (1 : ℚ) = (n : ℚ)
      exact ⟨1, by norm_num⟩
    · rfl
  · refine ⟨hBnonneg, ?_⟩
    change (0 : ℚ) ≤ (1 : ℚ) • (1 : ℚ)
    rw [smul_eq_mul]
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    intro t ht
    have ht0 : (0 : ℚ) ≤ t := ht.1
    have hLoc' : (0 : ℚ) ≤ fam.carrier ∧ fam.carrier ≤ 1 ∧ 0 ≤ fam.B := hLoc
    have htm : (0 : ℚ) ≤ t * (1 : ℚ) := mul_nonneg ht0 (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · exact hLoc'.1
    · exact hLoc'.2.1
    · have hB_eq : (toyMkStable fam (targetDataRule.cp • (1 : ℚ))).B = fam.B := rfl
      have hD_eq : (toyMkStable fam (targetDataRule.cp • (1 : ℚ))).D = (1 : ℚ) := by
        change targetDataRule.cp • (1 : ℚ) = (1 : ℚ)
        rw [show targetDataRule.cp = (1 : ℚ) from rfl, one_smul]
      rw [hB_eq, hD_eq, smul_eq_mul]
      linarith
  · intro s _hs
    have hs_eq : (toyMkStable fam (targetDataRule.cp • (1 : ℚ))).fibreModel s = toyModelData :=
      congrFun hfib s
    rw [hs_eq]
    change XiStableModelMemberFor toyGeometryTheory 1 1 unitGamma (targetPoly 1 1) toyModelData
    exact toy_xi_stable_for_one

/-- Constant output Mumford divisor function `Nout := 1`. -/
noncomputable def toyRuleNout (_fam : FamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ) : ℚ := 1

/-- Isomorphism relation on toy families (`fam' = fam` and scale parameter `e = 1`). -/
noncomputable def toyRuleIsoRel (fam fam' : FamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ) (e : ℚ) : Prop :=
  fam' = fam ∧ e = (1 : ℚ)

/-- Divisor map induced by toy isomorphism parameter `e`: `D ↦ e * D`. -/
noncomputable def toyRuleIsoDivMap (e : ℚ) (D : ℚ) : ℚ := e * D

/-- Concrete non-empty `FunctorialDivisorRule` value on the small model. -/
noncomputable def toyFunctorialDivisorRule :
    FunctorialDivisorRule toyGeometryTheory sourceDataTwo targetDataRule
      (FamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ) toyRuleInF ℚ ℚ
      toyRuleIsoRel toyRuleIsoDivMap toyMkStable where
  hd := rfl
  Nout := toyRuleNout
  pullFam := fun _ fam => fam
  pullDiv := fun _ D => D
  hInF_pull := fun _ _ h => h
  hMumford := by
    intro fam _hfam
    change ∃ n : ℕ, (1 : ℚ) = (n : ℚ)
    exact ⟨1, by norm_num⟩
  hEffective := by
    intro fam _hfam
    change (0 : ℚ) ≤ (1 : ℚ) • (1 : ℚ)
    rw [smul_eq_mul]
    norm_num
  hTargetS := by
    intro fam hfam
    exact toyMkStable_target_mem fam hfam
  hIso := by
    intro fam fam' e _hfam hrel
    rcases hrel with ⟨_heq, h2⟩
    change (1 : ℚ) • (1 : ℚ) = toyRuleIsoDivMap e ((1 : ℚ) • (1 : ℚ))
    rw [h2]
    simp [toyRuleIsoDivMap, smul_eq_mul]
  hBaseChange := by
    intro g fam _hfam
    rfl

/-- `toyFamilyData` belongs to the source subfunctor `toyRuleInF`. -/
theorem toyFamilyData_in_toyRuleInF : toyRuleInF toyFamilyData :=
  ⟨toyFamilyMember, rfl⟩

theorem toyRule_Dout_value (fam : FamilyData ℚ ℚ ℚ ℚ ℚ ℕ ℕ) :
    toyFunctorialDivisorRule.Dout fam = (1 : ℚ) := by
  change (1 : ℚ) • (1 : ℚ) = 1
  rw [one_smul]

/-- On a concrete family in the subfunctor, the rule outputs a target member (`D_{\mathfrak R}`). -/
theorem toyRule_applied_target_mem :
    SStableFamilyMem toyGeometryTheory
      (SRuleTargetModuli sourceDataTwo targetDataRule)
      (toyMkStable toyFamilyData (toyFunctorialDivisorRule.Dout toyFamilyData)) :=
  toyFunctorialDivisorRule.target_mem toyFamilyData toyFamilyData_in_toyRuleInF

/-- Base change compatibility instantiated on `toyFamilyData`. -/
theorem toyRule_baseChange_at_toyFamily (g : ℚ) :
    toyFunctorialDivisorRule.Dout (toyFunctorialDivisorRule.pullFam g toyFamilyData) =
      toyFunctorialDivisorRule.pullDiv g (toyFunctorialDivisorRule.Dout toyFamilyData) :=
  toyFunctorialDivisorRule.baseChange g toyFamilyData toyFamilyData_in_toyRuleInF

end TargetCore
end Papers.arxiv_2612_25799
