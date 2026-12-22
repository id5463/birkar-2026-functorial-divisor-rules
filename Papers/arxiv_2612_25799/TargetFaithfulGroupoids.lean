module
public import Mathlib

@[expose] public section

open CategoryTheory
open scoped CategoryTheory

namespace Papers.arxiv_2612_25799
namespace TargetFaithful

universe u v w vU

/-- Data and pullback/functoriality hypotheses for a functorial divisor rule over a fixed base.
`U` is the category of underlying family data `(X, B) → S`; `P.Cl u` models relative polarisation
classes (such as `MCl(X/S)`); `P.TDiv u` models target assigned divisors; `P.inF` and `P.inT` are the
object membership predicates for `𝔉(S)` and `𝔖_{Ξ'}(S)`; `P.Dassign u a` is `D_{𝔯}(X/S, B, A)`.
All fields are genuine types, predicates, functions, or mathematical equalities. -/
structure RuleSetting (U : Type u) [Category.{vU} U] where
  Cl : U → Type v
  TDiv : U → Type w
  inF : ∀ (u : U), Cl u → Prop
  inT : ∀ (u : U), TDiv u → Prop
  Dassign : ∀ (u : U), Cl u → TDiv u
  pullA : ∀ {u v' : U}, (u ⟶ v') → Cl v' → Cl u
  pullD : ∀ {u v' : U}, (u ⟶ v') → TDiv v' → TDiv u
  pullA_id : ∀ {u : U} (a : Cl u), pullA (𝟙 u) a = a
  pullA_comp : ∀ {a b c : U} (f : a ⟶ b) (g : b ⟶ c) (x : Cl c),
    pullA (f ≫ g) x = pullA f (pullA g x)
  pullD_id : ∀ {u : U} (d : TDiv u), pullD (𝟙 u) d = d
  pullD_comp : ∀ {a b c : U} (f : a ⟶ b) (g : b ⟶ c) (d : TDiv c),
    pullD (f ≫ g) d = pullD f (pullD g d)
  hinF_pull : ∀ {u v' : U} (f : u ⟶ v') (a : Cl v'), inF v' a → inF u (pullA f a)
  hinT_assign : ∀ (u : U) (a : Cl u), inF u a → inT u (Dassign u a)
  hRuleIso : ∀ {u v' : U} (e : u ≅ v') (a : Cl v'),
    Dassign u (pullA e.hom a) = pullD e.hom (Dassign v' a)

section FixedSetting

variable {U : Type u} [Category.{vU} U] (P : RuleSetting U)

/-- Objects of the source groupoid `𝔉^{gpd}(S)`: an underlying family `u`, a relative polarisation
class `a` on `u`, and proof that `(u, a)` belongs to `𝔉(S)`. -/
structure SrcObj (P : RuleSetting U) where
  u : U
  a : P.Cl u
  hmem : P.inF u a

/-- Morphisms (isomorphisms) of `𝔉^{gpd}(S)`: underlying isomorphism `e` together with class
preservation (`α^* (target class) = source class`, line 805). -/
structure SrcHom (P : RuleSetting U) (x y : SrcObj P) where
  e : x.u ≅ y.u
  hA : P.pullA e.hom y.a = x.a

/-- Objects of the target groupoid `𝔖_{Ξ'}^{gpd}(S)`. -/
structure TgtObj (P : RuleSetting U) where
  u : U
  d : P.TDiv u
  hT : P.inT u d

/-- Morphisms (isomorphisms) of `𝔖_{Ξ'}^{gpd}(S)` preserving the assigned divisor. -/
structure TgtHom (P : RuleSetting U) (x y : TgtObj P) where
  e : x.u ≅ y.u
  hD : P.pullD e.hom y.d = x.d

/-- Named constructor for source groupoid objects. -/
def mkSrcObj (P : RuleSetting U) (u : U) (a : P.Cl u) (hmem : P.inF u a) : SrcObj P :=
  ⟨u, a, hmem⟩

/-- Named constructor for target groupoid objects. -/
def mkTgtObj (P : RuleSetting U) (u : U) (d : P.TDiv u) (hT : P.inT u d) : TgtObj P :=
  ⟨u, d, hT⟩

theorem SrcHom.ext {P : RuleSetting U} {x y : SrcObj P} {f g : SrcHom P x y}
    (he : f.e = g.e) : f = g := by
  cases f with
  | mk e₁ h₁ =>
    cases g with
    | mk e₂ h₂ =>
      change e₁ = e₂ at he
      cases he
      rfl

theorem TgtHom.ext {P : RuleSetting U} {x y : TgtObj P} {f g : TgtHom P x y}
    (he : f.e = g.e) : f = g := by
  cases f with
  | mk e₁ h₁ =>
    cases g with
    | mk e₂ h₂ =>
      change e₁ = e₂ at he
      cases he
      rfl

/-- Equality of source objects with equal underlying and class fields. -/
theorem mkSrcObj_eq (P : RuleSetting U) {u : U} {a₁ a₂ : P.Cl u}
    (h₁ : P.inF u a₁) (h₂ : P.inF u a₂) (ha : a₁ = a₂) :
    mkSrcObj P u a₁ h₁ = mkSrcObj P u a₂ h₂ := by
  cases ha
  rfl

/-- Identity isomorphism in the source groupoid. -/
def srcId (P : RuleSetting U) (x : SrcObj P) : SrcHom P x x :=
  ⟨Iso.refl x.u, P.pullA_id x.a⟩

/-- Composition in the source groupoid (contravariant pullback composition). -/
def srcComp (P : RuleSetting U) {x y z : SrcObj P} (f : SrcHom P x y) (g : SrcHom P y z) : SrcHom P x z :=
  ⟨f.e.trans g.e,
    (P.pullA_comp f.e.hom g.e.hom z.a).trans ((congrArg (P.pullA f.e.hom) g.hA).trans f.hA)⟩

/-- Inverse of a source isomorphism (pullback along the inverse underlying isomorphism). -/
def srcInv (P : RuleSetting U) {x y : SrcObj P} (f : SrcHom P x y) : SrcHom P y x :=
  ⟨f.e.symm,
    (congrArg (P.pullA f.e.inv) f.hA.symm).trans
      ((P.pullA_comp f.e.inv f.e.hom y.a).symm.trans
        ((congrArg (fun (h : y.u ⟶ y.u) => P.pullA h y.a) f.e.inv_hom_id).trans (P.pullA_id y.a)))⟩

/-- Source groupoid `𝔉^{gpd}(S)`: category with all morphisms isomorphisms. -/
instance srcGroupoid (P : RuleSetting U) : Groupoid.{vU} (SrcObj P) where
  Hom := SrcHom P
  id := srcId P
  comp := srcComp P
  id_comp := fun {x y} (f : SrcHom P x y) =>
    SrcHom.ext (Iso.ext (Category.id_comp f.e.hom))
  comp_id := fun {x y} (f : SrcHom P x y) =>
    SrcHom.ext (Iso.ext (Category.comp_id f.e.hom))
  assoc := fun {a b c d} (f : SrcHom P a b) (g : SrcHom P b c) (h : SrcHom P c d) =>
    SrcHom.ext (Iso.ext (Category.assoc f.e.hom g.e.hom h.e.hom))
  inv := srcInv P
  inv_comp := fun {x y} (f : SrcHom P x y) =>
    SrcHom.ext (Iso.ext f.e.inv_hom_id)
  comp_inv := fun {x y} (f : SrcHom P x y) =>
    SrcHom.ext (Iso.ext f.e.hom_inv_id)

/-- Identity isomorphism in the target groupoid. -/
def tgtId (P : RuleSetting U) (x : TgtObj P) : TgtHom P x x :=
  ⟨Iso.refl x.u, P.pullD_id x.d⟩

/-- Composition in the target groupoid. -/
def tgtComp (P : RuleSetting U) {x y z : TgtObj P} (f : TgtHom P x y) (g : TgtHom P y z) : TgtHom P x z :=
  ⟨f.e.trans g.e,
    (P.pullD_comp f.e.hom g.e.hom z.d).trans ((congrArg (P.pullD f.e.hom) g.hD).trans f.hD)⟩

/-- Inverse isomorphism in the target groupoid. -/
def tgtInv (P : RuleSetting U) {x y : TgtObj P} (f : TgtHom P x y) : TgtHom P y x :=
  ⟨f.e.symm,
    (congrArg (P.pullD f.e.inv) f.hD.symm).trans
      ((P.pullD_comp f.e.inv f.e.hom y.d).symm.trans
        ((congrArg (fun (h : y.u ⟶ y.u) => P.pullD h y.d) f.e.inv_hom_id).trans (P.pullD_id y.d)))⟩

/-- Target groupoid `𝔖_{Ξ'}^{gpd}(S)`. -/
instance tgtGroupoid (P : RuleSetting U) : Groupoid.{vU} (TgtObj P) where
  Hom := TgtHom P
  id := tgtId P
  comp := tgtComp P
  id_comp := fun {x y} (f : TgtHom P x y) =>
    TgtHom.ext (Iso.ext (Category.id_comp f.e.hom))
  comp_id := fun {x y} (f : TgtHom P x y) =>
    TgtHom.ext (Iso.ext (Category.comp_id f.e.hom))
  assoc := fun {a b c d} (f : TgtHom P a b) (g : TgtHom P b c) (h : TgtHom P c d) =>
    TgtHom.ext (Iso.ext (Category.assoc f.e.hom g.e.hom h.e.hom))
  inv := tgtInv P
  inv_comp := fun {x y} (f : TgtHom P x y) =>
    TgtHom.ext (Iso.ext f.e.inv_hom_id)
  comp_inv := fun {x y} (f : TgtHom P x y) =>
    TgtHom.ext (Iso.ext f.e.hom_inv_id)

/-- Action of `R^{gpd}_S` on objects: retains `u` and replaces class by `Dassign` (line 1065). -/
def ruleFunctorObj (P : RuleSetting U) (x : SrcObj P) : TgtObj P :=
  ⟨x.u, P.Dassign x.u x.a, P.hinT_assign x.u x.a x.hmem⟩

/-- Action of `R^{gpd}_S` on morphisms: same underlying isomorphism, preserving assigned divisor
by rule isomorphism functoriality (lines 1049–1050). -/
def ruleFunctorMap (P : RuleSetting U) {x y : SrcObj P} (f : SrcHom P x y) :
    TgtHom P (ruleFunctorObj P x) (ruleFunctorObj P y) :=
  ⟨f.e, (P.hRuleIso f.e y.a).symm.trans (congrArg (P.Dassign x.u) f.hA)⟩

theorem ruleFunctorMap_id (P : RuleSetting U) (x : SrcObj P) :
    ruleFunctorMap P (srcId P x) = tgtId P (ruleFunctorObj P x) :=
  TgtHom.ext (Iso.ext rfl)

theorem ruleFunctorMap_comp (P : RuleSetting U) {x y z : SrcObj P}
    (f : SrcHom P x y) (g : SrcHom P y z) :
    ruleFunctorMap P (srcComp P f g) =
      tgtComp P (ruleFunctorMap P f) (ruleFunctorMap P g) :=
  TgtHom.ext (Iso.ext rfl)

/-- The induced groupoid functor `R^{gpd}_S : 𝔉^{gpd}(S) ⥤ 𝔖_{Ξ'}^{gpd}(S)` (lines 1392–1395). -/
def ruleFunctor (P : RuleSetting U) : SrcObj P ⥤ TgtObj P where
  obj := ruleFunctorObj P
  map := ruleFunctorMap P
  map_id := ruleFunctorMap_id P
  map_comp := ruleFunctorMap_comp P

theorem ruleFunctor_obj_eq (P : RuleSetting U) (x : SrcObj P) :
    (ruleFunctor P).obj x = ruleFunctorObj P x :=
  rfl

theorem ruleFunctor_map_eq (P : RuleSetting U) {x y : SrcObj P} (f : SrcHom P x y) :
    (ruleFunctor P).map f = ruleFunctorMap P f :=
  rfl

end FixedSetting

/-- Concrete non-trivial underlying groupoid carrier: two objects `u0`, `u1` and additive group
`ℤ` of morphisms between any two objects. -/
structure UnderObj where
  idx : Fin 2
  deriving DecidableEq

def u0 : UnderObj := ⟨0⟩
def u1 : UnderObj := ⟨1⟩

theorem u0_ne_u1 : u0 ≠ u1 := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg UnderObj.idx h)

/-- Groupoid structure on `UnderObj` with `ℤ` as morphism group. -/
instance underGroupoid : Groupoid.{0} UnderObj where
  Hom := fun _ _ => ℤ
  id := fun _ => (0 : ℤ)
  comp := fun f g => f + g
  id_comp := fun _ => zero_add _
  comp_id := fun _ => add_zero _
  assoc := fun f g h => add_assoc f g h
  inv := fun f => -f
  inv_comp := fun f => neg_add_cancel f
  comp_inv := fun f => add_neg_cancel f

/-- A non-identity automorphism of `u0` in the underlying groupoid (`1 : ℤ`). -/
def underOneHom : u0 ⟶ u0 := (1 : ℤ)

theorem underOneHom_ne_id : underOneHom ≠ 𝟙 u0 := by
  intro h
  have h' : (1 : ℤ) = 0 := h
  exact (by decide : (1 : ℤ) ≠ 0) h'

end TargetFaithful
end Papers.arxiv_2612_25799
