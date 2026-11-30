/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.QuantumEntropy
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Spectral calculus for block-diagonal matrices

Independent diagonalization of blocks gives the associated trace identities.
-/

@[expose] public section

noncomputable section
open scoped MatrixOrder ComplexOrder Kronecker
open Matrix Unitary

namespace C003B.SpectralBlockTrace
open QuantumEntropy PositiveTrace
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Independently diagonalize every physical output block. -/
def blockUnitary (U : n → unitary (Matrix m m ℂ)) :
    unitary (Matrix (m × n) (m × n) ℂ) :=
  ⟨Matrix.blockDiagonal (fun i => (U i : Matrix m m ℂ)), by
    rw [Unitary.mem_iff]
    constructor
    · change (Matrix.blockDiagonal _)ᴴ * Matrix.blockDiagonal _ = 1
      rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
      convert Matrix.blockDiagonal_one (m := m) (o := n) (α := ℂ) using 1
      congr 1
      funext i
      exact coe_star_mul_self (U i)
    · change Matrix.blockDiagonal _ * (Matrix.blockDiagonal _)ᴴ = 1
      rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
      convert Matrix.blockDiagonal_one (m := m) (o := n) (α := ℂ) using 1
      congr 1
      funext i
      exact coe_mul_star_self (U i)⟩

lemma blockDiagonal_spectral (M : n → Matrix m m ℂ) (hM : ∀ i, (M i).IsHermitian) :
    Matrix.blockDiagonal M = spectralState
      (blockUnitary (fun i => (hM i).eigenvectorUnitary))
      (fun x => (hM x.2).eigenvalues x.1) := by
  unfold spectralState
  rw [conjStarAlgAut_apply]
  change Matrix.blockDiagonal M = Matrix.blockDiagonal _ * realDiagonal _ *
    (Matrix.blockDiagonal _)ᴴ
  have hd : realDiagonal (fun x : m × n => (hM x.2).eigenvalues x.1) =
      Matrix.blockDiagonal (fun i => realDiagonal ((hM i).eigenvalues)) := by
    simp only [realDiagonal, Matrix.blockDiagonal_diagonal]
  rw [hd, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_mul]
  congr 1
  funext i
  exact (hM i).spectral_theorem

lemma cfc_blockDiagonal (f : ℝ → ℝ) (M : n → Matrix m m ℂ)
    (hM : ∀ i, (M i).IsHermitian) :
    cfc f (Matrix.blockDiagonal M) = Matrix.blockDiagonal (fun i => cfc f (M i)) := by
  rw [blockDiagonal_spectral M hM, spectralState,
    cfc_unitary_conjugate f _ (realDiagonal_isHermitian _), cfc_realDiagonal]
  rw [conjStarAlgAut_apply]
  change Matrix.blockDiagonal (fun i => ((hM i).eigenvectorUnitary : Matrix m m ℂ)) *
    realDiagonal (f ∘ fun x : m × n => (hM x.2).eigenvalues x.1) *
    (Matrix.blockDiagonal (fun i => ((hM i).eigenvectorUnitary : Matrix m m ℂ)))ᴴ =
      Matrix.blockDiagonal (fun i => cfc f (M i))
  have hd : realDiagonal (f ∘ fun x : m × n => (hM x.2).eigenvalues x.1) =
      Matrix.blockDiagonal (fun i => realDiagonal (f ∘ (hM i).eigenvalues)) := by
    simp only [realDiagonal, Matrix.blockDiagonal_diagonal, Function.comp_apply]
  rw [hd, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_mul]
  congr 1
  funext i
  conv_rhs => rw [(hM i).spectral_theorem]
  change _ = cfc f (conjStarAlgAut ℂ _ (hM i).eigenvectorUnitary
    (realDiagonal (hM i).eigenvalues))
  rw [cfc_unitary_conjugate f _ (realDiagonal_isHermitian _), cfc_realDiagonal]
  rfl

/-- Unitary change of helper basis, leaving the physical output untouched. -/
def helperUnitary (U : unitary (Matrix n n ℂ)) :
    unitary (Matrix (m × n) (m × n) ℂ) :=
  ⟨(1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ), by
    rw [Unitary.mem_iff]
    constructor
    · change ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ))ᴴ *
        ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) = 1
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
      rw [show (U : Matrix n n ℂ)ᴴ * U = 1 from coe_star_mul_self U, one_kronecker_one]
    · change ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) *
        ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ))ᴴ = 1
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
      rw [show (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 from coe_mul_star_self U,
        one_kronecker_one]⟩

/-- Conjugate the block-diagonal matrix by the lifted helper unitary. -/
def blockLift (U : unitary (Matrix n n ℂ)) (M : n → Matrix m m ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  conjStarAlgAut ℂ _ (helperUnitary (m := m) U) (Matrix.blockDiagonal M)

lemma matrixLog_blockLift (U : unitary (Matrix n n ℂ))
    (M : n → Matrix m m ℂ) (hM : ∀ i, (M i).IsHermitian) :
    matrixLog (blockLift U M) = blockLift U (fun i => matrixLog (M i)) := by
  rw [matrixLog, blockLift, cfc_unitary_conjugate Real.log _
    (Matrix.isHermitian_blockDiagonal_iff.mpr hM), cfc_blockDiagonal Real.log M hM]
  rfl

lemma trace_blockLift (U : unitary (Matrix n n ℂ)) (M : n → Matrix m m ℂ) :
    Matrix.trace (blockLift U M) = ∑ i, Matrix.trace (M i) := by
  rw [blockLift, trace_unitary_conjugate, Matrix.trace_blockDiagonal]

/-- Squared eigenbasis overlap; U and V are independent bases. -/
def overlap (U V : unitary (Matrix n n ℂ)) (i j : n) : ℝ :=
  Complex.normSq (((star U * V : unitary (Matrix n n ℂ)) : Matrix n n ℂ) i j)

lemma overlap_nonneg (U V : unitary (Matrix n n ℂ)) (i j : n) :
    0 ≤ overlap U V i j := Complex.normSq_nonneg _

lemma overlap_rows (U V : unitary (Matrix n n ℂ)) (i : n) :
    ∑ j, overlap U V i j = 1 := by
  let W : Matrix n n ℂ := ((star U * V : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
  change ∑ j, Complex.normSq (W i j) = 1
  have hW : W * Wᴴ = 1 := coe_mul_star_self (star U * V)
  have h := congrArg (fun A : Matrix n n ℂ => (A i i).re) hW
  simpa [Matrix.mul_apply, Complex.mul_re, Complex.normSq, pow_two] using h

lemma overlap_columns (U V : unitary (Matrix n n ℂ)) (j : n) :
    ∑ i, overlap U V i j = 1 := by
  let W : Matrix n n ℂ := ((star U * V : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
  change ∑ i, Complex.normSq (W i j) = 1
  have hW : Wᴴ * W = 1 := coe_star_mul_self (star U * V)
  have h := congrArg (fun A : Matrix n n ℂ => (A j j).re) hW
  simpa [Matrix.mul_apply, Complex.mul_re, Complex.normSq, pow_two] using h

end C003B.SpectralBlockTrace
