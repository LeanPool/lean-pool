/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE40LambdaA

/-! DRE45 PROOF.md G2–G4: exact inverse - dual physical trace in the two
label - diagonal inverse Gram blocks. The comparison matrices themselves are
arbitrary, so this identity does not pinch their helper coordinates. -/

@[expose] public section



noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE45DiagonalTrace
open C003B.BlockGap C149.DRE43ThresholdSupport
open C149.TwoEigenvalueBonus

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The physical inverse - dual range trace has exactly the two diagonal
resolvent traces. This is valid for rectangular and empty frames and retains
all off - diagonal helper - coordinate entries in C₀ and C₁. -/
theorem physical_inverse_dual_diagonal_trace
    (C₀ C₁ : Matrix k k ℂ) (c r : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (hd : 0 < 1 - c ^ 2 * r ^ 2)
    (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1)
    (hcap₀ : (Uᴴ * W) * (Uᴴ * W)ᴴ ≤ r ^ 2 • (1 : Matrix I I ℂ))
    (hcap₁ : (Uᴴ * W)ᴴ * (Uᴴ * W) ≤ r ^ 2 • (1 : Matrix J J ℂ)) :
    rTr ((C149.PhysicalHS.cqVectors c * C149.PhysicalHS.reference C₀ C₁ *
        (C149.PhysicalHS.cqVectors c)ᴴ) *
      C149.ThresholdMass.rangeProjection
        (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U W)) =
      rTr ((Uᴴ * C₀ * U) *
        ((1 - c ^ 2) • (1 - c ^ 2 • ((Uᴴ * W) * (Uᴴ * W)ᴴ))⁻¹)) +
      rTr ((Wᴴ * C₁ * W) *
        ((1 - c ^ 2) • (1 - c ^ 2 • ((Uᴴ * W)ᴴ * (Uᴴ * W)))⁻¹)) := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  obtain ⟨hdiag₀, hdiag₁⟩ :=
    dualGram_inverse_diagonals (Uᴴ * W) c r hc2 hd hcap₀ hcap₁
  rw [physical_mass_eq C₀ C₁ c hc hc1 U W hU hW]
  change rTr (fromBlocks (Uᴴ * C₀ * U) 0 0 (Wᴴ * C₁ * W) *
    (dualGram c (Uᴴ * W))⁻¹) = _
  rw [← C149.DRE43Completion.trace_labelPinch (Uᴴ * C₀ * U) (Wᴴ * C₁ * W)
    ((dualGram c (Uᴴ * W))⁻¹)]
  simp only [labelPinch, hdiag₀, hdiag₁, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    rTr_fromBlocks]


end C149.DRE45DiagonalTrace
