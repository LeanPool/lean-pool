/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45FiniteCertSigns

/-! The unused right kernel's comparison deficit on the same physical
rectangular witness. This is one source C5/CERT sector sign, not the full
finite CERT or a curved-profile theorem. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45SameWitnessRightDeficit
open C003B.BlockGap

variable {k I J : Type*} [Fintype k]
  [Fintype I] [Fintype J] [DecidableEq J]

/-- The right-sector comparison deficit is exactly C0 mass on the same
Y-kernel projection. The kernel PSD premise is an output of the physical
SamePacketC4 construction, not a second packet choice. -/
theorem right_sector_comparison_deficit
    (tau C₀ C₁ : Matrix k k ℂ) (W : Matrix k J ℂ)
    (Y : Matrix J I ℂ)
    (hSplit : C₀ + C₁ = tau)
    (hC₀ : C₀.PosSemidef)
    (hK : (1 - Y * Yᴴ : Matrix J J ℂ).PosSemidef) :
    let Pr := C149.DRE45ThreeSectorG5.Pright W (1-Y*Yᴴ)
    rTr (tau*Pr)-rTr (C₁*Pr)=rTr (C₀*Pr) ∧
      0 ≤ rTr (tau*Pr)-rTr (C₁*Pr) := by
  dsimp only
  have hPr : (C149.DRE45ThreeSectorG5.Pright W (1-Y*Yᴴ)).PosSemidef := by
    simpa only [C149.DRE45ThreeSectorG5.Pright,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
      hK.conjTranspose_mul_mul_same Wᴴ
  have heq :
      rTr (tau*C149.DRE45ThreeSectorG5.Pright W (1-Y*Yᴴ)) -
        rTr (C₁*C149.DRE45ThreeSectorG5.Pright W (1-Y*Yᴴ)) =
      rTr (C₀*C149.DRE45ThreeSectorG5.Pright W (1-Y*Yᴴ)) := by
    rw [← hSplit, Matrix.add_mul, rTr_add]
    ring
  exact ⟨heq, heq ▸ rTr_mul_nonneg hC₀ hPr⟩

end C149.DRE45SameWitnessRightDeficit
