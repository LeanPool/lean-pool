/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic

/-! Construction of coupled eigenvectors from an arbitrary complex orthogonal projection.
The finite two-projection plane decomposition and its trace identities appear in later modules. -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.ProjectionPlaneCoupling

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The top-left equation of actual projection idempotence. -/
theorem projection_block_high
    (H L B : Matrix n n ℂ)
    (hid : fromBlocks H B Bᴴ L * fromBlocks H B Bᴴ L = fromBlocks H B Bᴴ L) :
    H * H + B * Bᴴ = H := by
  simpa only [fromBlocks_multiply, toBlocks_fromBlocks₁₁] using
    congrArg Matrix.toBlocks₁₁ hid

omit [DecidableEq n] in
/-- The bottom-left equation of actual projection idempotence. -/
theorem projection_block_cross
    (H L B : Matrix n n ℂ)
    (hid : fromBlocks H B Bᴴ L * fromBlocks H B Bᴴ L = fromBlocks H B Bᴴ L) :
    Bᴴ * H + L * Bᴴ = Bᴴ := by
  simpa only [fromBlocks_multiply, toBlocks_fromBlocks₂₁] using
    congrArg Matrix.toBlocks₂₁ hid

/-- A diagonalizing unitary gives actual eigenvector columns. -/
theorem eigenframe_intertwine
    (H U D : Matrix n n ℂ) (hUU : U * Uᴴ = 1)
    (hD : Uᴴ * H * U = D) : H * U = U * D := by
  rw [← hD]
  simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]

/-- Actual paired-column equations. In the eigenbasis of the high block,
`K=Bᴴ U` has diagonal Gram `D-D²` and is an eigenframe for the low block
with complementary eigenvalues. No realness of B or U is assumed. -/
theorem coupling_equations
    (H L B U D : Matrix n n ℂ)
    (hid : fromBlocks H B Bᴴ L * fromBlocks H B Bᴴ L = fromBlocks H B Bᴴ L)
    (hUU : U * Uᴴ = 1)
    (hD : Uᴴ * H * U = D) :
    (Bᴴ * U)ᴴ * (Bᴴ * U) = D - D * D ∧
      L * (Bᴴ * U) = (Bᴴ * U) * (1 - D) := by
  have hHigh := projection_block_high H L B hid
  have hCross := projection_block_cross H L B hid
  have hBB : B * Bᴴ = H - H * H := by
    calc
      B * Bᴴ = (H * H + B * Bᴴ) - H * H := by abel
      _ = H - H * H := by rw [hHigh]
  have hLB : L * Bᴴ = Bᴴ - Bᴴ * H := by
    calc
      L * Bᴴ = (Bᴴ * H + L * Bᴴ) - Bᴴ * H := by abel
      _ = Bᴴ - Bᴴ * H := by rw [hCross]
  have hHU := eigenframe_intertwine H U D hUU hD
  constructor
  · calc
      (Bᴴ * U)ᴴ * (Bᴴ * U) = Uᴴ * (B * Bᴴ) * U := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * (H - H * H) * U := by rw [hBB]
      _ = Uᴴ * H * U - Uᴴ * (H * H) * U := by noncomm_ring
      _ = D - D * D := by
        rw [hD]
        congr 1
        calc
          Uᴴ * (H * H) * U = (Uᴴ * H) * (H * U) := by noncomm_ring
          _ = (Uᴴ * H) * (U * D) := by rw [hHU]
          _ = D * D := by rw [← Matrix.mul_assoc, hD]
  · calc
      L * (Bᴴ * U) = (L * Bᴴ) * U := by rw [Matrix.mul_assoc]
      _ = (Bᴴ - Bᴴ * H) * U := by rw [hLB]
      _ = Bᴴ * U - Bᴴ * (H * U) := by noncomm_ring
      _ = Bᴴ * U - Bᴴ * (U * D) := by rw [hHU]
      _ = (Bᴴ * U) * (1 - D) := by noncomm_ring

/-- This specializes the paired-column equations to the spectral theorem of
the actual high block. Thus diagonalization is proved, not a premise. -/
theorem spectral_coupling_equations
    (H L B : Matrix n n ℂ) (hH : H.IsHermitian)
    (hid : fromBlocks H B Bᴴ L * fromBlocks H B Bᴴ L = fromBlocks H B Bᴴ L) :
    let U : Matrix n n ℂ := hH.eigenvectorUnitary
    let D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    (Bᴴ * U)ᴴ * (Bᴴ * U) = D - D * D ∧
      L * (Bᴴ * U) = (Bᴴ * U) * (1 - D) := by
  dsimp only
  apply coupling_equations H L B (hH.eigenvectorUnitary : Matrix n n ℂ)
    (diagonal (RCLike.ofReal ∘ hH.eigenvalues)) hid
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using
      hH.conjStarAlgAut_star_eigenvectorUnitary

/-- A high singleton has no coupling column. This includes both eigenvalue
endpoints and is the exact ingredient needed before arbitrary singleton
padding. -/
theorem singleton_column_zero
    (K : Matrix n n ℂ) (w : n → ℂ)
    (hGram : Kᴴ * K = diagonal w) (i : n) (hi : w i = 0) :
    K *ᵥ Pi.single i 1 = 0 := by
  apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero K (Pi.single i 1)).mp
  rw [hGram, Matrix.diagonal_mulVec_single, hi]
  simp


end C149.ProjectionPlaneCoupling
