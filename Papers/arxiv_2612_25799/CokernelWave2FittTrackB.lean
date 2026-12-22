module
public import Mathlib
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.FittingIdeal.Determinant
public import TauCeti.RingTheory.FittingIdeal.Prod
public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import PaperLib.RingTheory.FittingIdeal.Basic
public import PaperLib.RingTheory.FittingIdeal.Exact

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace CokernelWave2

/-!
# Track-B Fitting ideals: base change, presentations, products, exact sequences, and rectangular minors

General finite-module Fitting ideal properties complementing wave 1's square matrix formulas:
`Fitt_0(M) = ⊤ ↔ M = 0` (`Subsingleton`), tensor-product base change of Fitting ideals,
torsion characterization of `Fitt_0 ≠ ⊥` over a domain, presentation/minors formulas for
cokernels, multiplicativity of `Fitt_0` over finite products and principal quotient products,
short-exact `Fitt_0` multiplicativity/supermultiplicativity, prime ideal/fibre criteria, and
base change of explicitly defined rectangular submatrix minor ideals.
-/

section GeneralModuleFitt

variable {R : Type*} [CommRing R]

/-- `Fitt_0(M) = ⊤` if and only if `M` is zero (`Subsingleton`) for finite `M`. -/
theorem fittingIdeal_zero_eq_top_iff_subsingleton (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : TauCeti.fittingIdeal R M 0 = ⊤ ↔ Subsingleton M :=
  TauCeti.fittingIdeal_zero_eq_top_iff

/-- Extending `Fitt_0(M)` to `S` gives `⊤` iff `S ⊗[R] M = 0` (`Subsingleton`). -/
theorem fittingIdeal_zero_map_eq_top_iff_tensor_subsingleton (M : Type*) [AddCommGroup M]
    [Module R M] [Module.Finite R M] (S : Type*) [CommRing S] [Algebra R S] :
    (TauCeti.fittingIdeal R M 0).map (algebraMap R S) = ⊤ ↔ Subsingleton (S ⊗[R] M) :=
  TauCeti.fittingIdeal_zero_map_eq_top_iff S

/-- Tensor-product base change formula for arbitrary index `k` of Fitting ideals. -/
theorem fittingIdeal_tensor_baseChange_eq_map (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (S : Type*) [CommRing S] [Algebra R S] (k : ℕ) :
    TauCeti.fittingIdeal S (S ⊗[R] M) k = (TauCeti.fittingIdeal R M k).map (algebraMap R S) :=
  TauCeti.fittingIdeal_baseChange (R := R) (M := M) (S := S) (k := k)

/-- Tensor-product base change formula for `Fitt_0`. -/
theorem fittingIdeal_tensor_baseChange_zero_eq_map (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (S : Type*) [CommRing S] [Algebra R S] :
    TauCeti.fittingIdeal S (S ⊗[R] M) 0 = (TauCeti.fittingIdeal R M 0).map (algebraMap R S) :=
  TauCeti.fittingIdeal_baseChange (R := R) (M := M) (S := S) (k := 0)

/-- Over an integral domain, `Fitt_0(M) ≠ ⊥` iff `M` is a torsion module (nonzero generic fibre cokernel). -/
theorem fittingIdeal_zero_ne_bot_iff_isTorsion_module (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [IsDomain R] :
    TauCeti.fittingIdeal R M 0 ≠ ⊥ ↔ Module.IsTorsion R M :=
  TauCeti.fittingIdeal_zero_ne_bot_iff_isTorsion

/-- `Fitt_0` invariance under linear equivalence of modules, for any index `k`. -/
theorem fittingIdeal_congr_of_linearEquiv {M M' : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [AddCommGroup M'] [Module R M'] [Module.Finite R M']
    (e : M ≃ₗ[R] M') (k : ℕ) :
    TauCeti.fittingIdeal R M k = TauCeti.fittingIdeal R M' k :=
  TauCeti.fittingIdeal_congr e k

/-- Fitting ideals computed from any surjective presentation from a finite free module. -/
theorem fittingIdeal_eq_minorsIdeal_ker_of_surjective {F M : Type*} [AddCommGroup F]
    [Module R F] [Module.Free R F] [Module.Finite R F] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (φ : F →ₗ[R] M) (hφ : Function.Surjective φ) (k : ℕ) :
    TauCeti.fittingIdeal R M k = (LinearMap.ker φ).minorsIdeal (Module.finrank R F - k) :=
  TauCeti.fittingIdeal_eq_minorsIdeal_ker (φ := φ) hφ k

/-- `Fitt_0` of coker `φ` for `φ : F → G` is `⊤` iff the cokernel module is `Subsingleton`. -/
theorem fittingIdeal_coker_zero_eq_top_iff_subsingleton {F G : Type*} [AddCommGroup F]
    [Module R F] [AddCommGroup G] [Module R G] [Module.Finite R G] (φ : F →ₗ[R] G) :
    TauCeti.fittingIdeal R (G ⧸ LinearMap.range φ) 0 = ⊤ ↔ Subsingleton (G ⧸ LinearMap.range φ) :=
  TauCeti.fittingIdeal_zero_eq_top_iff

/-- Over a domain, `Fitt_0` of coker `φ` is nonzero iff the cokernel module is torsion. -/
theorem fittingIdeal_coker_zero_ne_bot_iff_isTorsion {F G : Type*} [AddCommGroup F]
    [Module R F] [AddCommGroup G] [Module R G] [Module.Finite R G] [IsDomain R]
    (φ : F →ₗ[R] G) :
    TauCeti.fittingIdeal R (G ⧸ LinearMap.range φ) 0 ≠ ⊥ ↔
      Module.IsTorsion R (G ⧸ LinearMap.range φ) :=
  TauCeti.fittingIdeal_zero_ne_bot_iff_isTorsion

/-- Fitting ideal of coker of a square endomorphism expressed via minors of its range for all `k`. -/
theorem fittingIdeal_coker_eq_minorsIdeal_range {F : Type*} [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] (ψ : F →ₗ[R] F) (k : ℕ) :
    TauCeti.fittingIdeal R (F ⧸ LinearMap.range ψ) k =
      (LinearMap.range ψ).minorsIdeal (Module.finrank R F - k) := by
  have h := TauCeti.fittingIdeal_eq_minorsIdeal_ker (φ := (LinearMap.range ψ).mkQ)
    (Submodule.mkQ_surjective _) k
  rw [Submodule.ker_mkQ] at h
  exact h

/-- Ambient-rank bound: minors ideals above `finrank` vanish. -/
theorem minorsIdeal_eq_bot_above_finrank {F : Type*} [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] (N : Submodule R F) {p : ℕ}
    (hp : Module.finrank R F < p) : N.minorsIdeal p = ⊥ :=
  Submodule.minorsIdeal_eq_bot_of_finrank_lt N hp

/-- Prime ideal containment criterion: `Fitt_k(M) ≤ p` iff `k < dim_{κ(p)} (κ(p) ⊗[R] M)`. -/
theorem fittingIdeal_le_prime_iff_lt_residue_finrank (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (p : Ideal R) [p.IsPrime] (k : ℕ) :
    TauCeti.fittingIdeal R M k ≤ p ↔
      k < Module.finrank p.ResidueField (p.ResidueField ⊗[R] M) :=
  TauCeti.fittingIdeal_le_iff_lt_finrank p k

/-- `k = 0` prime containment criterion: `Fitt_0(M) ⊆ p` iff the fibre `κ(p) ⊗[R] M` is nonzero
(has positive finite dimension). -/
theorem fittingIdeal_zero_le_prime_iff_pos_residue_finrank (M : Type*) [AddCommGroup M]
    [Module R M] [Module.Finite R M] (p : Ideal R) [p.IsPrime] :
    TauCeti.fittingIdeal R M 0 ≤ p ↔
      0 < Module.finrank p.ResidueField (p.ResidueField ⊗[R] M) :=
  TauCeti.fittingIdeal_le_iff_lt_finrank p 0

/-- Prime spectrum zero locus of `Fitt_k` is the locus where fibre rank exceeds `k` (PaperLib). -/
theorem mem_zeroLocus_fittingIdeal_iff_fibre_rank (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] {k : ℕ} {p : PrimeSpectrum R} :
    p ∈ PrimeSpectrum.zeroLocus (TauCeti.fittingIdeal R M k : Set R) ↔
      k < Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) :=
  TauCeti.mem_zeroLocus_fittingIdeal_iff

end GeneralModuleFitt

section ProductAndExactFitt

variable {R : Type*} [CommRing R]

/-- `Fitt_0` multiplicativity over binary product of finite modules. -/
theorem fittingIdeal_prod_zero_eq_mul {M N : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N] :
    TauCeti.fittingIdeal R (M × N) 0 =
      TauCeti.fittingIdeal R M 0 * TauCeti.fittingIdeal R N 0 :=
  TauCeti.fittingIdeal_prod_zero (R := R) (M := M) (N := N)

/-- `Fitt_0` multiplicativity over finite Pi products of finite modules. -/
theorem fittingIdeal_pi_zero_eq_prod {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)] :
    TauCeti.fittingIdeal R ((i : ι) → M i) 0 = ∏ i, TauCeti.fittingIdeal R (M i) 0 :=
  TauCeti.fittingIdeal_pi_zero (R := R) (M := M)

/-- `Fitt_0` of a finite product of principal ideal quotients is the product of those ideals. -/
theorem fittingIdeal_pi_quot_ideal_eq_prod {ι : Type*} [Fintype ι] (I : ι → Ideal R) :
    TauCeti.fittingIdeal R (∀ i, R ⧸ I i) 0 = ∏ i, (I i) := by
  rw [TauCeti.fittingIdeal_pi_zero (R := R) (M := fun i : ι => R ⧸ I i)]
  simp only [TauCeti.fittingIdeal_quotient_zero]

/-- Supermultiplicativity of `Fitt_0` in a right-exact sequence `M₁ → M₂ → M₃ → 0`. -/
theorem fittingIdeal_zero_mul_le_of_rightExact {M₁ M₂ M₃ : Type*} [AddCommGroup M₁]
    [Module R M₁] [Module.Finite R M₁] [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    TauCeti.fittingIdeal R M₁ 0 * TauCeti.fittingIdeal R M₃ 0 ≤ TauCeti.fittingIdeal R M₂ 0 :=
  TauCeti.fittingIdeal_zero_mul_le_of_exact hfg hg

/-- Exact multiplicativity of `Fitt_0` for short exact sequences with square-presented third term
(PaperLib `TauCeti.fittingIdeal_zero_eq_mul_of_exact_of_ker_eq_range`). -/
theorem fittingIdeal_zero_eq_mul_of_shortExact {M₁ M₂ M₃ F : Type*} [AddCommGroup M₁]
    [Module R M₁] [Module.Finite R M₁] [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₃] [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (ψ : F →ₗ[R] F) {π₃ : F →ₗ[R] M₃} (hπ₃ : Function.Surjective π₃)
    (hker : LinearMap.ker π₃ = LinearMap.range ψ) :
    TauCeti.fittingIdeal R M₂ 0 =
      TauCeti.fittingIdeal R M₁ 0 * TauCeti.fittingIdeal R M₃ 0 :=
  TauCeti.fittingIdeal_zero_eq_mul_of_exact_of_ker_eq_range hf hfg hg ψ hπ₃ hker

/-- Short exact sequence ending in a square cokernel: `Fitt_0(M₂) = Fitt_0(M₁) · (det ψ)`. -/
theorem fittingIdeal_zero_eq_mul_span_det_of_shortExact_coker {M₁ M₂ F : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁] [AddCommGroup M₂] [Module R M₂]
    [Module.Finite R M₂] [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
    {ψ : F →ₗ[R] F} {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] (F ⧸ LinearMap.range ψ)}
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    TauCeti.fittingIdeal R M₂ 0 =
      TauCeti.fittingIdeal R M₁ 0 * Ideal.span {ψ.det} := by
  have h := TauCeti.fittingIdeal_zero_eq_mul_of_exact_of_ker_eq_range hf hfg hg ψ
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _)
  rw [LinearMap.fittingIdeal_coker_zero_eq_span_det] at h
  exact h

/-- Cokernel minors formula for coordinate presentations: `Fitt_0` of coker `ψ` on `ι → R`. -/
theorem fittingIdeal_coker_coordinate_eq_minorsIdeal_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (ι → R) →ₗ[R] (ι → R)) :
    TauCeti.fittingIdeal R ((ι → R) ⧸ LinearMap.range ψ) 0 =
      (LinearMap.range ψ).minorsIdeal (Fintype.card ι) := by
  have h := fittingIdeal_coker_eq_minorsIdeal_range ψ 0
  rw [Nat.sub_zero, Module.finrank_pi] at h
  exact h

/-- Determinantal description of `Fitt_0((ι → R) ⧸ N)`: generated by determinants of square
matrices `B` all of whose rows lie in `N` (Stacks Tag 07Z6 algebraic form). -/
theorem fittingIdeal_zero_quot_submodule_eq_span_row_dets {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Submodule R (ι → R)) :
    TauCeti.fittingIdeal R ((ι → R) ⧸ N) 0 =
      Ideal.span {r : R | ∃ B : Matrix ι ι R, (∀ i, B i ∈ N) ∧ B.det = r} := by
  have h := TauCeti.fittingIdeal_eq_minorsIdeal_ker (φ := N.mkQ) (Submodule.mkQ_surjective _) 0
  rw [Submodule.ker_mkQ, Nat.sub_zero, Module.finrank_pi] at h
  rw [h, Submodule.minorsIdeal_card_eq_span_det]

/-- Determinantal description of `Fitt_0` of a coker endomorphism on `ι → R` via square matrices
whose rows lie in `LinearMap.range ψ`. -/
theorem fittingIdeal_zero_coker_eq_span_range_row_dets {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (ι → R) →ₗ[R] (ι → R)) :
    TauCeti.fittingIdeal R ((ι → R) ⧸ LinearMap.range ψ) 0 =
      Ideal.span {r : R | ∃ B : Matrix ι ι R,
        (∀ i, B i ∈ LinearMap.range ψ) ∧ B.det = r} :=
  fittingIdeal_zero_quot_submodule_eq_span_row_dets (LinearMap.range ψ)

end ProductAndExactFitt

section RectangularMinors

/-- Ideal generated by `p × p` submatrix determinants of a rectangular matrix `A` selected by
arbitrary row and column index maps (need not be injective). -/
noncomputable def rectMinorIdeal {R m n : Type*} [CommRing R] (A : Matrix m n R) (p : ℕ) : Ideal R :=
  Ideal.span {x : R | ∃ (row : Fin p → m) (col : Fin p → n), (A.submatrix row col).det = x}

/-- Each selected `p × p` submatrix determinant belongs to `rectMinorIdeal`. -/
theorem det_submatrix_mem_rectMinorIdeal {R m n : Type*} [CommRing R] (A : Matrix m n R)
    (p : ℕ) (row : Fin p → m) (col : Fin p → n) :
    (A.submatrix row col).det ∈ rectMinorIdeal A p :=
  Ideal.subset_span ⟨row, col, rfl⟩

/-- Universal containment property for `rectMinorIdeal`. -/
theorem rectMinorIdeal_le_iff {R m n : Type*} [CommRing R] (A : Matrix m n R) (p : ℕ)
    {I : Ideal R} :
    rectMinorIdeal A p ≤ I ↔
      ∀ (row : Fin p → m) (col : Fin p → n), (A.submatrix row col).det ∈ I := by
  unfold rectMinorIdeal
  rw [Ideal.span_le]
  constructor
  · intro h row col
    exact h ⟨row, col, rfl⟩
  · intro h x hx
    obtain ⟨row, col, rfl⟩ := hx
    exact h row col

/-- Base change of rectangular `p × p` minor ideals commutes with `Ideal.map` for arbitrary
ring homomorphisms `f : R →+* S` (non-square matrices `A : Matrix m n R`, minor size `p`). -/
theorem map_rectMinorIdeal_eq {R S m n : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix m n R) (p : ℕ) :
    Ideal.map f (rectMinorIdeal A p) = rectMinorIdeal (A.map f) p := by
  have hset : f '' {x : R | ∃ (row : Fin p → m) (col : Fin p → n), (A.submatrix row col).det = x} =
      {x : S | ∃ (row : Fin p → m) (col : Fin p → n), ((A.map f).submatrix row col).det = x} := by
    ext x
    constructor
    · rintro ⟨y, ⟨row, col, hy⟩, rfl⟩
      refine ⟨row, col, ?_⟩
      rw [← hy]
      exact (RingHom.map_det_submatrix f A row col).symm
    · rintro ⟨row, col, hx⟩
      refine ⟨(A.submatrix row col).det, ⟨row, col, rfl⟩, ?_⟩
      rw [RingHom.map_det_submatrix f A row col, hx]
  unfold rectMinorIdeal
  rw [Ideal.map_span]
  exact congrArg Ideal.span hset

/-- Mapping a rectangular minor ideal along a composition of ring homs equals mapping along `g.comp f`. -/
theorem map_rectMinorIdeal_comp {R S T m n : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (A : Matrix m n R) (p : ℕ) :
    Ideal.map g (Ideal.map f (rectMinorIdeal A p)) =
      rectMinorIdeal (A.map (g.comp f)) p := by
  rw [map_rectMinorIdeal_eq, map_rectMinorIdeal_eq]
  congr 1
  ext i j
  rfl

end RectangularMinors

end CokernelWave2
end Papers.arxiv_2612_25799
