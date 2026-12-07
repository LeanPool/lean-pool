/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126TraceNormCore
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! Tensor and dependent block identities for the trace norm.

The norm is the sum of the Euclidean singular values. The transport proofs use the positive
square root of the Gram matrix.
-/

@[expose] public section

noncomputable section
namespace C126TraceNormProducts
open C126TypedCyclicDraft C126TraceNormCore
open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker
attribute [local instance] Classical.propDecidable

/-- Ordinary spectral binding for the finitely supported singular-value sequence. -/
theorem singularValues_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : E →ₗ[ℂ] E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    L.singularValues.sum (fun _ s => s) =
      ∑ i : Fin n, Real.sqrt (L.isSymmetric_adjoint_comp_self.eigenvalues hn i) := by
  subst hn
  change linearTraceNorm L = _
  rw [linearTraceNorm_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact L.singularValues_fin rfl i

/-- Bind the linear-map Gram operator to the literal matrix Gram operator. -/
theorem euclidean_gram {A : Type} [Fintype A] (x : Matrix A A ℂ) :
    (Matrix.toEuclideanLin x).adjoint ∘ₗ Matrix.toEuclideanLin x =
      Matrix.toEuclideanLin (xᴴ * x) := by
  classical
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (Matrix.toLpLin_mul 2 2 2 _ _).symm

/-- The original norm, expressed using the actual Gram eigenvalues. -/
theorem traceNorm_eq_sqrt_gram_eigenvalues {A : Type} [Fintype A] (x : Matrix A A ℂ) :
    traceNorm x = ∑ i : A,
      Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self x).eigenvalues i) := by
  classical
  unfold traceNorm
  rw [singularValues_sum _ (finrank_euclideanSpace (𝕜 := ℂ) (ι := A))]
  have hg := euclidean_gram x
  simp only [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀]
  simp only [hg]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _).symm

/-- Spectral trace of the positive square root, with zero eigenvalues retained. -/
theorem trace_sqrt_eq_sum {A : Type} [Fintype A] (x : Matrix A A ℂ)
    (hx : Matrix.PosSemidef x) :
    (Matrix.trace (CFC.sqrt x)).re =
      ∑ i : A, Real.sqrt (hx.isHermitian.eigenvalues i) := by
  classical
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ x, hx.1.cfc_eq]
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Function.comp_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Real.coe_sqrt, Real.coe_toNNReal', hx.eigenvalues_nonneg i]

/-- Exact actual-norm bridge; no alternative matrix norm is introduced. -/
theorem traceNorm_eq_trace_sqrt {A : Type} [Fintype A] (x : Matrix A A ℂ) :
    traceNorm x = (Matrix.trace (CFC.sqrt (xᴴ * x))).re := by
  classical
  rw [traceNorm_eq_sqrt_gram_eigenvalues,
    trace_sqrt_eq_sum _ (Matrix.posSemidef_conjTranspose_mul_self x)]

/-- PSD equality applies to every finite type, including the empty type. -/
theorem traceNorm_positive_trace {A : Type} [Fintype A] (x : Matrix A A ℂ)
    (hx : Matrix.PosSemidef x) : traceNorm x = (tr x).re := by
  classical
  erw [traceNorm_eq_trace_sqrt, hx.isHermitian.eq,
    CFC.sqrt_mul_self x hx.nonneg]
  rfl

/-- Hermitian traces are real; used only to distribute the real part of a product. -/
theorem trace_im_eq_zero {A : Type} [Fintype A] (x : Matrix A A ℂ)
    (hx : Matrix.IsHermitian x) : (Matrix.trace x).im = 0 := by
  classical
  rw [hx.trace_eq_sum_eigenvalues]
  simp

/-- The supplied tensor is literally Mathlib's Kronecker matrix. -/
theorem tensor_eq_kronecker {A B : Type} (x : Matrix A A ℂ) (y : Matrix B B ℂ) :
    Matrix.of (tensor x y) = x ⊗ₖ y := rfl

/-- The actual Gram matrix transports through the all-matrix tensor product. -/
theorem tensor_gram {A B : Type} [Fintype A] [Fintype B]
    (x : Matrix A A ℂ) (y : Matrix B B ℂ) :
    (Matrix.of (tensor x y))ᴴ * Matrix.of (tensor x y) = Matrix.of (tensor (xᴴ * x) (yᴴ * y)) := by
  classical
  simp only [tensor_eq_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]

/-- PSD square-root transport, derived by positive-root uniqueness. -/
theorem sqrt_tensor {A B : Type} [Fintype A] [Fintype B]
    (x : Matrix A A ℂ) (y : Matrix B B ℂ) (hx : Matrix.PosSemidef x) (hy : Matrix.PosSemidef y) :
    CFC.sqrt (Matrix.of (tensor x y)) =
      Matrix.of (tensor (CFC.sqrt (A := Matrix A A ℂ) x) (CFC.sqrt (A := Matrix B B ℂ) y)) := by
  classical
  apply CFC.sqrt_unique
  · change ((CFC.sqrt x) ⊗ₖ (CFC.sqrt y)) * ((CFC.sqrt x) ⊗ₖ (CFC.sqrt y)) = x ⊗ₖ y
    simp only [← Matrix.mul_kronecker_mul,
      CFC.sqrt_mul_sqrt_self x hx.nonneg, CFC.sqrt_mul_sqrt_self y hy.nonneg]
  · exact ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg x)).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg y))).nonneg

/-- Genuine generic tensor multiplicativity for arbitrary complex matrices. -/
theorem traceNorm_tensor {A B : Type} [Fintype A] [Fintype B]
    (x : Matrix A A ℂ) (y : Matrix B B ℂ) :
    traceNorm (tensor x y) = traceNorm x * traceNorm y := by
  classical
  erw [traceNorm_eq_trace_sqrt, tensor_gram,
    sqrt_tensor _ _ (Matrix.posSemidef_conjTranspose_mul_self x)
      (Matrix.posSemidef_conjTranspose_mul_self y),
    tensor_eq_kronecker, Matrix.trace_kronecker,
    traceNorm_eq_trace_sqrt x, traceNorm_eq_trace_sqrt y]
  simp only [Complex.mul_re,
    trace_im_eq_zero _ (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (xᴴ * x))).isHermitian,
    trace_im_eq_zero _ (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (yᴴ * y))).isHermitian,
    mul_zero, sub_zero]

/-- The exact typed change of coordinates from T × Sigma B to Sigma (T × B). -/
def jointIndexEquiv {K T : Type} {B : K → Type} :
    (T × Sigma B) ≃ Sigma (fun j => T × B j) where
  toFun := fun ⟨t, ⟨j, b⟩⟩ => ⟨j, (t, b)⟩
  invFun := fun ⟨j, (t, b)⟩ => (t, ⟨j, b⟩)
  left_inv := by rintro ⟨t, j, b⟩; rfl
  right_inv := by rintro ⟨j, t, b⟩; rfl

/-- Equality of whole matrices, including every unequal-flag entry. -/
theorem jointDiagonal_eq_block_submatrix {K T : Type} {B : K → Type}
    (x : ∀ j, Matrix (T × B j) (T × B j) ℂ) :
    Matrix.of (jointDiagonal x) =
      (Matrix.blockDiagonal' x).submatrix jointIndexEquiv jointIndexEquiv := by
  classical
  funext a b
  rcases a with ⟨t, j, a⟩
  rcases b with ⟨u, k, b⟩
  by_cases h : j = k
  · subst k
    simp [jointDiagonal, Matrix.submatrix, jointIndexEquiv]
  · simp [jointDiagonal, Matrix.submatrix, jointIndexEquiv, Matrix.blockDiagonal'_apply, h]

/-- PSD block sum follows from the block square-root factorization. -/
theorem posSemidef_blockDiagonal {K : Type} [Finite K] {B : K → Type}
    [∀ j, Finite (B j)] (x : ∀ j, Matrix (B j) (B j) ℂ) (hx : ∀ j, Matrix.PosSemidef (x j)) :
    Matrix.PosSemidef (Matrix.blockDiagonal' x) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : ∀ j, Fintype (B j) := fun j => Fintype.ofFinite (B j)
  let s : ∀ j, Matrix (B j) (B j) ℂ := fun j => CFC.sqrt (x j)
  have hs (j) : (s j)ᴴ = s j := (CFC.sqrt_nonneg (x j)).posSemidef.isHermitian.eq
  have heq : (Matrix.blockDiagonal' s)ᴴ * Matrix.blockDiagonal' s =
      Matrix.blockDiagonal' x := by
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    congr 1
    funext j
    rw [hs j]
    exact CFC.sqrt_mul_sqrt_self (x j) (hx j).nonneg
  rw [← heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Whole dependent flag matrix is PSD when every full T × B_j block is PSD. -/
theorem posSemidef_jointDiagonal {K T : Type} [Finite K] [Finite T]
    {B : K → Type} [∀ j, Finite (B j)]
    (x : ∀ j, Matrix (T × B j) (T × B j) ℂ) (hx : ∀ j, Matrix.PosSemidef (x j)) :
    Matrix.PosSemidef (Matrix.of (jointDiagonal x)) := by
  classical
  let _ : ∀ j, Finite (T × B j) := fun j => inferInstance
  rw [jointDiagonal_eq_block_submatrix]
  exact (posSemidef_blockDiagonal x hx).submatrix _

/-- Multiplicativity of the actual dependent block embedding. -/
theorem jointDiagonal_mul {K T : Type} [Fintype K] [Fintype T]
    {B : K → Type} [∀ j, Fintype (B j)]
    (x y : ∀ j, Matrix (T × B j) (T × B j) ℂ) :
    Matrix.of (jointDiagonal x) * Matrix.of (jointDiagonal y) =
      Matrix.of (jointDiagonal (fun j => x j * y j)) := by
  classical
  simp only [jointDiagonal_eq_block_submatrix]
  erw [Matrix.submatrix_mul_equiv _ _ _ jointIndexEquiv _, ← Matrix.blockDiagonal'_mul]

/-- The adjoint also transports, with every off-diagonal block retained. -/
theorem jointDiagonal_conjTranspose {K T : Type} {B : K → Type}
    (x : ∀ j, Matrix (T × B j) (T × B j) ℂ) :
    (Matrix.of (jointDiagonal x))ᴴ = Matrix.of (jointDiagonal (fun j => (x j)ᴴ)) := by
  classical
  simp only [jointDiagonal_eq_block_submatrix, Matrix.conjTranspose_submatrix,
    Matrix.blockDiagonal'_conjTranspose]

/-- Actual dependent block Gram identity. -/
theorem jointDiagonal_gram {K T : Type} [Fintype K] [Fintype T]
    {B : K → Type} [∀ j, Fintype (B j)] (x : ∀ j, Matrix (T × B j) (T × B j) ℂ) :
    (Matrix.of (jointDiagonal x))ᴴ * Matrix.of (jointDiagonal x) =
      Matrix.of (jointDiagonal (fun j => (x j)ᴴ * x j)) := by
  erw [jointDiagonal_conjTranspose, jointDiagonal_mul]

/-- Actual positive-root block transport, by uniqueness rather than a norm premise. -/
theorem sqrt_jointDiagonal {K T : Type} [Fintype K] [Fintype T]
    {B : K → Type} [∀ j, Fintype (B j)]
    (x : ∀ j, Matrix (T × B j) (T × B j) ℂ) (hx : ∀ j, Matrix.PosSemidef (x j)) :
    CFC.sqrt (Matrix.of (jointDiagonal x)) =
      Matrix.of (jointDiagonal (fun j => CFC.sqrt (A := Matrix (T × B j) (T × B j) ℂ) (x j))) := by
  classical
  apply CFC.sqrt_unique
  · change Matrix.of (jointDiagonal (fun j => CFC.sqrt (A := Matrix (T × B j) (T × B j) ℂ) (x j))) *
      Matrix.of (jointDiagonal (fun j => CFC.sqrt (A := Matrix (T × B j) (T × B j) ℂ) (x j))) = _
    erw [jointDiagonal_mul]
    apply congrArg (fun z : ∀ j, Matrix (T × B j) (T × B j) ℂ => Matrix.of (jointDiagonal z))
    funext j
    exact CFC.sqrt_mul_sqrt_self (x j) (hx j).nonneg
  · exact (posSemidef_jointDiagonal _
      (fun j => Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (x j)))).nonneg

/-- Trace adds over the literal dependent full blocks. -/
theorem trace_jointDiagonal {K T : Type} [Fintype K] [Fintype T]
    {B : K → Type} [∀ j, Fintype (B j)] (x : ∀ j, Matrix (T × B j) (T × B j) ℂ) :
    Matrix.trace (Matrix.of (jointDiagonal x)) = ∑ j, Matrix.trace (x j) := by
  classical
  change (∑ a : T × Sigma B, jointDiagonal x a a) = ∑ j, ∑ a : T × B j, x j a a
  simp only [jointDiagonal, dite_true, Fintype.sum_prod_type, Fintype.sum_sigma]
  exact Finset.sum_comm

/-- Genuine all-matrix dependent flag additivity of the original norm. -/
theorem traceNorm_jointDiagonal {K T : Type} [Fintype K] [Fintype T]
    {B : K → Type} [∀ j, Fintype (B j)] (x : ∀ j, Matrix (T × B j) (T × B j) ℂ) :
    traceNorm (jointDiagonal x) = ∑ j, traceNorm (x j) := by
  classical
  erw [traceNorm_eq_trace_sqrt, jointDiagonal_gram,
    sqrt_jointDiagonal _ (fun j => Matrix.posSemidef_conjTranspose_mul_self (x j)),
    trace_jointDiagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (traceNorm_eq_trace_sqrt (x j)).symm

/-- The finite zero-dimensional boundary of the actual singular-value norm. -/
theorem traceNorm_empty {A : Type} [Fintype A] [IsEmpty A] (x : Matrix A A ℂ) :
    traceNorm x = 0 := by
  erw [traceNorm_eq_trace_sqrt]
  simp [Matrix.trace]

/-- Unit boundary, on the exact PUnit tensor unit used by the source. -/
theorem traceNorm_unit : traceNorm (1 : Matrix PUnit PUnit ℂ) = 1 := by
  rw [traceNorm_positive_trace _ Matrix.PosSemidef.one]
  simp [tr]

end C126TraceNormProducts
