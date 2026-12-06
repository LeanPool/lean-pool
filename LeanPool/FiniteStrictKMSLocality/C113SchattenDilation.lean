/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113SchattenOne
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! The genuine Hermitian dilation identity for the existing square-root
Schatten-one quantity. No singular-value, norm or dilation identity is assumed. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.SchattenOne
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

lemma sqrt_trace_eq_sum {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (Matrix.trace (CFC.sqrt A)).re = ∑ i, Real.sqrt (hA.isHermitian.eigenvalues i) := by
  rw [CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc,
    hA.isHermitian.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Matrix.trace_diagonal,
    Function.comp_def, -Unitary.conjStarAlgAut_apply]

omit [DecidableEq n] in
/-- Equality of the square-root traces of XXᴴ and XᴴX is derived from their
actual characteristic polynomials and Hermitian spectral calculus. -/
theorem sqrt_trace_mul_conjTranspose (X : Matrix n n ℂ) :
    (letI : DecidableEq n := Classical.decEq n
     (Matrix.trace (CFC.sqrt (X * Xᴴ))).re =
        (Matrix.trace (CFC.sqrt (Xᴴ * X))).re) := by
  classical
  have hA : (X * Xᴴ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self Xᴴ
  have hB := Matrix.posSemidef_conjTranspose_mul_self X
  have he : hA.isHermitian.eigenvalues = hB.isHermitian.eigenvalues :=
    (hA.isHermitian.eigenvalues_eq_eigenvalues_iff hB.isHermitian).mpr
      (Matrix.charpoly_mul_comm X Xᴴ)
  rw [sqrt_trace_eq_sum hA, sqrt_trace_eq_sum hB, he]

/-- The full trace norm is invariant under adjoint, for arbitrary matrices. -/
theorem norm_conjTranspose (X : Matrix n n ℂ) : norm Xᴴ = norm X := by
  simpa [norm, CFC.abs, star_eq_conjTranspose] using sqrt_trace_mul_conjTranspose X

omit [DecidableEq n] [DecidableEq p] in
lemma trace_blockDiagonal (A : Matrix n n ℂ) (D : Matrix p p ℂ) :
    Matrix.trace (Matrix.fromBlocks A 0 0 D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

omit [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] in
/-- Positivity of a genuine block diagonal matrix, including singular blocks. -/
lemma posSemidef_blockDiagonal [Finite n] [Finite p] {A : Matrix n n ℂ} {D : Matrix p p ℂ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  let : Fintype n := Fintype.ofFinite n
  let : Fintype p := Fintype.ofFinite p
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hD.isHermitian, ?_⟩
  intro x
  have hx : x = Sum.elim (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j)) := by
    funext i
    cases i <;> rfl
  rw [hx]
  simpa [Function.star_sumElim, Matrix.fromBlocks_mulVec,
    sumElim_dotProduct_sumElim] using add_nonneg
      (hA.dotProduct_mulVec_nonneg (fun i => x (Sum.inl i)))
      (hD.dotProduct_mulVec_nonneg (fun j => x (Sum.inr j)))

omit [DecidableEq n] [DecidableEq p] in
/-- Square roots of block diagonal PSD matrices are proved blockwise by
uniqueness of the actual CFC positive square root. -/
theorem sqrt_blockDiagonal {A : Matrix n n ℂ} {D : Matrix p p ℂ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (letI : DecidableEq n := Classical.decEq n
     letI : DecidableEq p := Classical.decEq p
     CFC.sqrt (Matrix.fromBlocks A 0 0 D) =
        Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt D)) := by
  classical
  apply CFC.sqrt_unique
  · simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      CFC.sqrt_mul_sqrt_self D hD.nonneg]
  · exact (posSemidef_blockDiagonal (CFC.sqrt_nonneg A).posSemidef
      (CFC.sqrt_nonneg D).posSemidef).nonneg

/-- Hermitian dilation, with the original matrix as upper off-diagonal block. -/
def dilation (X : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks 0 X Xᴴ 0

omit [Fintype n] [DecidableEq n] in
lemma dilation_isHermitian (X : Matrix n n ℂ) : (dilation X).IsHermitian :=
  Matrix.IsHermitian.fromBlocks (Matrix.isHermitian_zero) rfl (Matrix.isHermitian_zero)

/-- The complete dilation cost is exactly twice the genuine original norm. -/
theorem norm_dilation (X : Matrix n n ℂ) : norm (dilation X) = 2 * norm X := by
  have hs : (dilation X)ᴴ * dilation X = Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
    rw [(dilation_isHermitian X).eq]
    simp [dilation, Matrix.fromBlocks_multiply]
  have hA : (X * Xᴴ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self Xᴴ
  rw [norm_eq_sqrt_trace, hs, sqrt_blockDiagonal hA
    (Matrix.posSemidef_conjTranspose_mul_self X), trace_blockDiagonal, Complex.add_re,
    sqrt_trace_mul_conjTranspose, ← norm_eq_sqrt_trace]
  ring

/-- The triangle inequality for all complex matrices follows from the
verified Hermitian triangle inequality and the proved exact dilation cost. -/
theorem norm_add_le_all_matrices (X Y : Matrix n n ℂ) :
    norm (X + Y) ≤ norm X + norm Y := by
  have h := norm_add_le (dilation_isHermitian X) (dilation_isHermitian Y)
  have he : dilation X + dilation Y = dilation (X + Y) := by
    simp [dilation, Matrix.fromBlocks_add]
  rw [he, norm_dilation, norm_dilation, norm_dilation] at h
  linarith

end C113.SchattenOne
