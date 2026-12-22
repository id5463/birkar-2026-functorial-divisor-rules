module
public import Mathlib
public import TauCeti.RingTheory.FittingIdeal.Determinant

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace CokernelAlgebra

/-!
# Ideal base change, determinant/Fitting ideals in families, and minor-size chains

Pure ring-theoretic core for base-change compatibility of cokernel determinant ideals
(§4 `prop-determinantal-divisors-families`, items (2) and (3)) and the combinatorics
of maximal-minor sizes feeding Fitting ideals.
-/

section BaseChange

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] {T : Type*} [CommRing T]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant commutes with entrywise application of a ring homomorphism. -/
theorem det_map_eq (f : R →+* S) (A : Matrix ι ι R) : (A.map f).det = f A.det := by
  first
  | exact (RingHom.map_det f A).symm
  | simpa using (RingHom.map_det f A).symm

/-- Mapping the determinant ideal along `f` gives the determinant ideal of the mapped matrix. -/
theorem map_span_det_eq (f : R →+* S) (A : Matrix ι ι R) :
    Ideal.map f (Ideal.span {A.det}) = Ideal.span {(A.map f).det} := by
  rw [Ideal.map_span, Set.image_singleton, det_map_eq]

/-- `Fitt_0` of a square cokernel commutes with arbitrary commutative ring base change.

This is the matrix-local algebraic form of `D_{g_X^* Φ} = g_X^* D_Φ` (base change of ideal sheaves).
-/
theorem fittingIdeal_coker_map_matrix_eq (f : R →+* S) (A : Matrix ι ι R) :
    Ideal.map f (TauCeti.fittingIdeal R ((ι → R) ⧸ LinearMap.range A.mulVecLin) 0) =
      TauCeti.fittingIdeal S ((ι → S) ⧸ LinearMap.range (A.map f).mulVecLin) 0 := by
  rw [Matrix.fittingIdeal_coker_zero_eq_span_det A,
    Matrix.fittingIdeal_coker_zero_eq_span_det (A.map f), map_span_det_eq]

/-- Transposed orientation of `fittingIdeal_coker_map_matrix_eq`. -/
theorem map_fittingIdeal_coker_eq_fittingIdeal_coker_map (f : R →+* S) (A : Matrix ι ι R) :
    TauCeti.fittingIdeal S ((ι → S) ⧸ LinearMap.range (A.map f).mulVecLin) 0 =
      Ideal.map f (TauCeti.fittingIdeal R ((ι → R) ⧸ LinearMap.range A.mulVecLin) 0) :=
  (fittingIdeal_coker_map_matrix_eq f A).symm

/-- Base change of the determinant ideal along `f` followed by `g` equals base change along `g.comp f`. -/
theorem map_span_det_comp (f : R →+* S) (g : S →+* T) (A : Matrix ι ι R) :
    Ideal.map g (Ideal.map f (Ideal.span {A.det})) =
      Ideal.map (g.comp f) (Ideal.span {A.det}) :=
  Ideal.map_map f g

/-- Applying `A.map` twice with `f` then `g` agrees with mapping by `g.comp f`. -/
theorem matrix_map_comp (f : R →+* S) (g : S →+* T) (A : Matrix ι ι R) :
    (A.map f).map g = A.map (g.comp f) := by
  ext i j
  rfl

/-- Pulling back the determinant ideal twice gives the determinant ideal after composite map. -/
theorem map_span_det_double_eq (f : R →+* S) (g : S →+* T) (A : Matrix ι ι R) :
    Ideal.map g (Ideal.map f (Ideal.span {A.det})) =
      Ideal.span {(A.map (g.comp f)).det} := by
  rw [map_span_det_comp, map_span_det_eq]

/-- Pulling back the determinant ideal twice also agrees with mapping `A.map f` by `g`. -/
theorem map_span_det_twice_map_eq (f : R →+* S) (g : S →+* T) (A : Matrix ι ι R) :
    Ideal.map g (Ideal.map f (Ideal.span {A.det})) =
      Ideal.map g (Ideal.span {(A.map f).det}) := by
  rw [map_span_det_eq]

/-- Twice-pulled-back `Fitt_0` equals one-pullback of `Fitt_0` along `g.comp f`. -/
theorem fittingIdeal_coker_double_map_matrix_eq (f : R →+* S) (g : S →+* T) (A : Matrix ι ι R) :
    Ideal.map g (Ideal.map f
        (TauCeti.fittingIdeal R ((ι → R) ⧸ LinearMap.range A.mulVecLin) 0)) =
      TauCeti.fittingIdeal T
        ((ι → T) ⧸ LinearMap.range (A.map (g.comp f)).mulVecLin) 0 := by
  rw [Matrix.fittingIdeal_coker_zero_eq_span_det A,
    Matrix.fittingIdeal_coker_zero_eq_span_det (A.map (g.comp f)), Ideal.map_map,
    map_span_det_eq (g.comp f) A]

/-- `Fitt_0` after mapping `A` by `f` then `g` equals the composite-mapped `Fitt_0` from `R`. -/
theorem fittingIdeal_coker_comp_map_matrix_eq (f : R →+* S) (g : S →+* T) (A : Matrix ι ι R) :
    TauCeti.fittingIdeal T ((ι → T) ⧸ LinearMap.range ((A.map f).map g).mulVecLin) 0 =
      Ideal.map (g.comp f)
        (TauCeti.fittingIdeal R ((ι → R) ⧸ LinearMap.range A.mulVecLin) 0) := by
  rw [← fittingIdeal_coker_map_matrix_eq g (A.map f),
    ← fittingIdeal_coker_map_matrix_eq f A, Ideal.map_map]

/-- Unit determinant stays a unit after applying any ring homomorphism. -/
theorem isUnit_det_map (f : R →+* S) (A : Matrix ι ι R) (hA : IsUnit A.det) :
    IsUnit (A.map f).det := by
  rw [det_map_eq]
  exact hA.map f

/-- Mapping a unit determinant ideal yields the unit ideal. -/
theorem map_span_det_eq_top_of_isUnit_det (f : R →+* S) (A : Matrix ι ι R) (hA : IsUnit A.det) :
    Ideal.map f (Ideal.span {A.det}) = ⊤ := by
  rw [map_span_det_eq, Ideal.span_singleton_eq_top]
  exact isUnit_det_map f A hA

/-- If the determinant ideal is `⊤` over `R`, its image is `⊤` over `S` (no surjectivity needed). -/
theorem map_span_det_eq_top_of_eq_top (f : R →+* S) (A : Matrix ι ι R)
    (h : Ideal.span {A.det} = ⊤) : Ideal.map f (Ideal.span {A.det}) = ⊤ :=
  map_span_det_eq_top_of_isUnit_det f A (Ideal.span_singleton_eq_top.1 h)

/-- Surjective base change of a trivial determinant ideal remains trivial (paper-localized form). -/
theorem map_span_det_eq_top_of_surjective (f : R →+* S) (_hf : Function.Surjective f)
    (A : Matrix ι ι R) (h : Ideal.span {A.det} = ⊤) :
    Ideal.map f (Ideal.span {A.det}) = ⊤ :=
  map_span_det_eq_top_of_eq_top f A h

/-- Mapped `Fitt_0` is `⊤` whenever `A.det` is a unit over `R`. -/
theorem fittingIdeal_coker_map_eq_top_of_isUnit_det (f : R →+* S) (A : Matrix ι ι R)
    (hA : IsUnit A.det) :
    TauCeti.fittingIdeal S ((ι → S) ⧸ LinearMap.range (A.map f).mulVecLin) 0 = ⊤ := by
  rw [← fittingIdeal_coker_map_matrix_eq f A, map_span_det_eq_top_of_isUnit_det f A hA]

/-- Specialization of base change to a quotient ring `R ⧸ I` (restriction to a closed subscheme). -/
theorem fittingIdeal_coker_quotient_map_eq (I : Ideal R) (A : Matrix ι ι R) :
    Ideal.map (Ideal.Quotient.mk I)
        (TauCeti.fittingIdeal R ((ι → R) ⧸ LinearMap.range A.mulVecLin) 0) =
      TauCeti.fittingIdeal (R ⧸ I)
        ((ι → R ⧸ I) ⧸ LinearMap.range (A.map (Ideal.Quotient.mk I)).mulVecLin) 0 :=
  fittingIdeal_coker_map_matrix_eq (Ideal.Quotient.mk I) A

end BaseChange

section MinorCounting

variable {R : Type*} [CommRing R] {ι : Type*}

/-- Number of `r`-element subsets of `Fin N` is `N.choose r` (choices of `r` column indices). -/
theorem card_powersetCard_fin_univ (N r : ℕ) :
    ((Finset.univ : Finset (Fin N)).powersetCard r).card = Nat.choose N r := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Membership in `r`-element column-index subsets is exactly having cardinality `r`. -/
theorem mem_powersetCard_fin_univ_iff (N r : ℕ) (s : Finset (Fin N)) :
    s ∈ (Finset.univ : Finset (Fin N)).powersetCard r ↔ s.card = r := by
  rw [Finset.mem_powersetCard]
  exact ⟨fun h => h.2, fun h => ⟨Finset.subset_univ s, h⟩⟩

/-- Number of `r`-element subsets of a general finite index type `ι`. -/
theorem card_powersetCard_univ_eq_choose [Fintype ι] (r : ℕ) :
    ((Finset.univ : Finset ι).powersetCard r).card = (Fintype.card ι).choose r := by
  rw [Finset.card_powersetCard, Finset.card_univ]

end MinorCounting

section MinorsChain

variable {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F]

/-- Minors ideals are antitone in minor size: `k ≤ m → minorsIdeal m ≤ minorsIdeal k`. -/
theorem minorsIdeal_le_of_le (N : Submodule R F) {k m : ℕ} (hkm : k ≤ m) :
    N.minorsIdeal m ≤ N.minorsIdeal k :=
  N.minorsIdeal_antitone hkm

/-- Successor step of minors-ideal containment: `I_{p+1}(N) ≤ I_p(N)`. -/
theorem minorsIdeal_succ_le_of_step (N : Submodule R F) (p : ℕ) :
    N.minorsIdeal (p + 1) ≤ N.minorsIdeal p :=
  N.minorsIdeal_succ_le p

/-- The `0`-th minors ideal is the whole ring. -/
theorem minorsIdeal_zero_eq_top_ideal (N : Submodule R F) : N.minorsIdeal 0 = ⊤ :=
  N.minorsIdeal_zero

/-- Fitting ideals increase in index: `Fitt_k(M) ≤ Fitt_{k+1}(M)`. -/
theorem fittingIdeal_le_succ (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (k : ℕ) : TauCeti.fittingIdeal R M k ≤ TauCeti.fittingIdeal R M (k + 1) :=
  TauCeti.fittingIdeal_monotone R M (Nat.le_succ k)

end MinorsChain

end CokernelAlgebra
end Papers.arxiv_2612_25799
