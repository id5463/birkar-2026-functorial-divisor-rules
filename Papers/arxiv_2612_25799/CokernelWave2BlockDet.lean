module
public import Mathlib
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.FittingIdeal.Determinant

@[expose] public section

namespace Papers.arxiv_2612_25799
namespace CokernelWave2

/-!
# Block triangular determinants and determinant multiplicativity on extensions

Pure algebra lemmas for `det` multiplicativity in extensions (supporting the pattern
`det P^l = det P^{l-1} · det(Sym^l ...)` in `prop:2968`, TeX lines 3067–3076) and for `Fitt_0`
of block presentations:

- block upper/lower triangular determinant factorization and its principal ideal product form;
- invariance of block determinant ideals under multiplication by invertible block-diagonal matrices;
- `LinearMap.det` multiplicativity on an invariant submodule plus quotient and under composition;
- the `Fitt_0` formula for cokernels presented by block upper triangular matrices.
-/

section BlockDet

variable {R : Type*} [CommRing R]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Block upper triangular determinant factorization: `det (fromBlocks A B 0 C) = det A * det C`. -/
theorem det_fromBlocks_lower_zero (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R) :
    (Matrix.fromBlocks A B 0 C).det = A.det * C.det :=
  Matrix.det_fromBlocks_zero₂₁ A B C

/-- Block lower triangular determinant factorization: `det (fromBlocks A 0 C D) = det A * det D`. -/
theorem det_fromBlocks_upper_zero (A : Matrix m m R) (C : Matrix n m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A 0 C D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₁₂ A C D

/-- Principal determinant ideal of a block upper triangular matrix is the product of the diagonal blocks' determinant ideals. -/
theorem span_det_fromBlocks_lower_zero_eq_mul (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n n R) :
    Ideal.span {(Matrix.fromBlocks A B 0 C).det} = Ideal.span {A.det} * Ideal.span {C.det} := by
  rw [Matrix.det_fromBlocks_zero₂₁]
  exact (Ideal.span_singleton_mul_span_singleton _ _).symm

/-- Principal determinant ideal of a block lower triangular matrix is the product of the diagonal blocks' determinant ideals. -/
theorem span_det_fromBlocks_upper_zero_eq_mul (A : Matrix m m R) (C : Matrix n m R)
    (D : Matrix n n R) :
    Ideal.span {(Matrix.fromBlocks A 0 C D).det} = Ideal.span {A.det} * Ideal.span {D.det} := by
  rw [Matrix.det_fromBlocks_zero₁₂]
  exact (Ideal.span_singleton_mul_span_singleton _ _).symm

/-- Left multiplication of a block upper triangular matrix by a block diagonal matrix is block diagonal on blocks. -/
theorem fromBlocks_diag_mul_block_upper (U : Matrix m m R) (V : Matrix n n R)
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R) :
    Matrix.fromBlocks U 0 0 V * Matrix.fromBlocks A B 0 C =
      Matrix.fromBlocks (U * A) (U * B) 0 (V * C) := by
  simp only [Matrix.fromBlocks_multiply, zero_mul, mul_zero, zero_add, add_zero]

/-- Right multiplication of a block upper triangular matrix by a block diagonal matrix is block upper triangular. -/
theorem fromBlocks_block_upper_mul_diag (U : Matrix m m R) (V : Matrix n n R)
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R) :
    Matrix.fromBlocks A B 0 C * Matrix.fromBlocks U 0 0 V =
      Matrix.fromBlocks (A * U) (B * V) 0 (C * V) := by
  simp only [Matrix.fromBlocks_multiply, zero_mul, mul_zero, zero_add, add_zero]

/-- Left multiplication by a block-diagonal matrix with unit diagonal determinants preserves the block determinant ideal. -/
theorem span_det_blockDiag_mul_block_upper_eq (U : Matrix m m R) (V : Matrix n n R)
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R)
    (hU : IsUnit U.det) (hV : IsUnit V.det) :
    Ideal.span {(Matrix.fromBlocks U 0 0 V * Matrix.fromBlocks A B 0 C).det} =
      Ideal.span {A.det} * Ideal.span {C.det} := by
  rw [← Ideal.span_singleton_mul_span_singleton,
    fromBlocks_diag_mul_block_upper, Matrix.det_fromBlocks_zero₂₁]
  have hdet : ((U * A).det * (V * C).det) = (U.det * V.det) * (A.det * C.det) := by
    rw [Matrix.det_mul, Matrix.det_mul]
    ring
  rw [hdet]
  exact Ideal.span_singleton_mul_left_unit (hU.mul hV) (A.det * C.det)

/-- Right multiplication by a block-diagonal matrix with unit diagonal determinants preserves the block determinant ideal. -/
theorem span_det_block_upper_mul_blockDiag_eq (U : Matrix m m R) (V : Matrix n n R)
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R)
    (hU : IsUnit U.det) (hV : IsUnit V.det) :
    Ideal.span {(Matrix.fromBlocks A B 0 C * Matrix.fromBlocks U 0 0 V).det} =
      Ideal.span {A.det} * Ideal.span {C.det} := by
  rw [← Ideal.span_singleton_mul_span_singleton,
    fromBlocks_block_upper_mul_diag, Matrix.det_fromBlocks_zero₂₁]
  have hdet : ((A * U).det * (C * V).det) = (U.det * V.det) * (A.det * C.det) := by
    rw [Matrix.det_mul, Matrix.det_mul]
    ring
  rw [hdet]
  exact Ideal.span_singleton_mul_left_unit (hU.mul hV) (A.det * C.det)

/-- Determinant of a block-diagonal matrix product with upper triangular factor is multiplicative in all three blocks. -/
theorem det_blockDiag_mul_block_upper (U : Matrix m m R) (V : Matrix n n R)
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R) :
    (Matrix.fromBlocks U 0 0 V * Matrix.fromBlocks A B 0 C).det =
      (U.det * A.det) * (V.det * C.det) := by
  rw [fromBlocks_diag_mul_block_upper, Matrix.det_fromBlocks_zero₂₁, Matrix.det_mul, Matrix.det_mul]

/-- `Fitt_0` of a cokernel presented by a block upper triangular square matrix equals the product of the diagonal determinant ideals. -/
theorem fittingIdeal_coker_fromBlocks_lower_zero_eq_mul (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n n R) :
    TauCeti.fittingIdeal R
        ((m ⊕ n → R) ⧸ LinearMap.range (Matrix.fromBlocks A B 0 C).mulVecLin) 0 =
      Ideal.span {A.det} * Ideal.span {C.det} := by
  rw [Matrix.fittingIdeal_coker_zero_eq_span_det]
  exact span_det_fromBlocks_lower_zero_eq_mul A B C

/-- `Fitt_0` of a cokernel presented by a block-diagonally left-scaled upper triangular matrix is unchanged
when `U, V` have unit determinant. -/
theorem fittingIdeal_coker_blockDiag_mul_block_upper_eq (U : Matrix m m R) (V : Matrix n n R)
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R)
    (hU : IsUnit U.det) (hV : IsUnit V.det) :
    TauCeti.fittingIdeal R
        ((m ⊕ n → R) ⧸ LinearMap.range
          (Matrix.fromBlocks U 0 0 V * Matrix.fromBlocks A B 0 C).mulVecLin) 0 =
      Ideal.span {A.det} * Ideal.span {C.det} := by
  rw [Matrix.fittingIdeal_coker_zero_eq_span_det]
  exact span_det_blockDiag_mul_block_upper_eq U V A B C hU hV

end BlockDet

section LinearDetMultiplicative

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- `LinearMap.det` is multiplicative under composition of endomorphisms (ideal form). -/
theorem span_det_linearMap_comp_eq (f g : V →ₗ[R] V) :
    Ideal.span {LinearMap.det (f.comp g)} =
      Ideal.span {f.det} * Ideal.span {g.det} := by
  rw [LinearMap.det_comp]
  exact (Ideal.span_singleton_mul_span_singleton _ _).symm

/-- `LinearMap.det` is multiplicative under composition of endomorphisms (value form). -/
theorem linearMap_det_comp_eq (f g : V →ₗ[R] V) :
    LinearMap.det (f.comp g) = LinearMap.det f * LinearMap.det g :=
  LinearMap.det_comp f g

/-- Determinant multiplicativity on a short exact sequence of an endomorphism: if `W` is an invariant
submodule (`W ≤ W.comap e`), then `det e = det (e|_W) · det (e induced on V ⧸ W)`. -/
theorem linearMap_det_eq_restrict_mul_mapQ (W : Submodule R V) [Module.Free R W]
    [Module.Finite R W] [Module.Free R (V ⧸ W)] [Module.Finite R V]
    (e : V →ₗ[R] V) (he : W ≤ W.comap e) :
    LinearMap.det e = LinearMap.det (e.restrict he) * LinearMap.det (W.mapQ W e he) :=
  LinearMap.det_eq_det_mul_det W e he

/-- Principal determinant ideal multiplicativity on a short exact sequence of an endomorphism with an
invariant submodule. -/
theorem span_det_linearMap_eq_mul_restrict_mapQ (W : Submodule R V) [Module.Free R W]
    [Module.Finite R W] [Module.Free R (V ⧸ W)] [Module.Finite R V]
    (e : V →ₗ[R] V) (he : W ≤ W.comap e) :
    Ideal.span {LinearMap.det e} =
      Ideal.span {LinearMap.det (e.restrict he)} *
        Ideal.span {LinearMap.det (W.mapQ W e he)} := by
  rw [linearMap_det_eq_restrict_mul_mapQ W e he]
  exact (Ideal.span_singleton_mul_span_singleton _ _).symm

/-- Determinant multiplicativity for two commuting-compatible short exact sequences (`W` invariant under both `f` and `g`):
the restriction and quotient maps compose, giving `det (f ∘ g) = det (f|_W ∘ g|_W) · det (mapQ f ∘ mapQ g)`. -/
theorem span_det_invariant_comp_eq (W : Submodule R V) [Module.Free R W]
    [Module.Finite R W] [Module.Free R (V ⧸ W)] [Module.Finite R V]
    (f g : V →ₗ[R] V) (hf : W ≤ W.comap f) (hg : W ≤ W.comap g) :
    Ideal.span {LinearMap.det (f.comp g)} =
      Ideal.span {LinearMap.det (f.restrict hf ∘ₗ g.restrict hg)} *
        Ideal.span {LinearMap.det ((W.mapQ W f hf).comp (W.mapQ W g hg))} := by
  have hfg : W ≤ W.comap (f.comp g) := by
    intro x hx
    have hgx : g x ∈ W := hg hx
    exact hf hgx
  have hres : (f.comp g).restrict hfg = (f.restrict hf).comp (g.restrict hg) := by
    ext x
    rfl
  have hmap : (W.mapQ W (f.comp g) hfg) = (W.mapQ W f hf).comp (W.mapQ W g hg) := by
    ext x
    rfl
  rw [← hres, ← hmap]
  exact span_det_linearMap_eq_mul_restrict_mapQ W (f.comp g) hfg

end LinearDetMultiplicative

end CokernelWave2
end Papers.arxiv_2612_25799
