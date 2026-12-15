/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45PhysicalInputMasses
public import LeanPool.C149.C149DRE45SameWitnessPartialIso

/-! Positive-mode form of the actual right comparison mass. Zero singular
right partners vanish on the same rectangular partial-isometry witness. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45PositiveRightMass
open C003B.BlockGap C149.DRE43Completion

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq k] [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem right_diagonal_zero_of_zero_partner
    (C₁ : Matrix k k ℂ) (W : Matrix k J ℂ) (Y : Matrix J I ℂ)
    (i : I) (hzero : C149.DRE45SamePacketC4.column Y i = 0) :
    (((W*Y)ᴴ*C₁*(W*Y)) i i).re=0 := by
  have hy : ∀ j : J, Y j i=0 := by
    intro j
    have h := congrArg (fun M : Matrix J Unit ℂ => M j ()) hzero
    simpa [C149.DRE45SamePacketC4.column] using h
  have hwy : ∀ a : k, (W*Y) a i=0 := by
    intro a
    simp [Matrix.mul_apply, hy]
  have hcwy : ∀ a : k, (C₁*(W*Y)) a i=0 := by
    intro a
    simp [Matrix.mul_apply, hwy]
  have hz : (((W*Y)ᴴ*C₁*(W*Y)) i i)=0 := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, hcwy]
  rw [hz]
  rfl

omit [DecidableEq k] [DecidableEq I] in
/-- The all-column input-mass identity can be restricted to strictly positive
singular modes without losing the literal unused right-kernel term. -/
theorem right_mass_positive_modes
    (C₁ : Matrix k k ℂ) (W : Matrix k J ℂ) (Y : Matrix J I ℂ)
    (sigma : I → ℝ) (hs : ∀ i, 0 ≤ sigma i)
    (hzero : ∀ i, sigma i = 0 → C149.DRE45SamePacketC4.column Y i = 0) :
    mass C₁ W =
      (∑ i : I, if 0 < sigma i then
        (((W*Y)ᴴ*C₁*(W*Y)) i i).re else 0) +
      rTr (C₁*(W*(1-Y*Yᴴ)*Wᴴ)) := by
  rw [C149.DRE45PhysicalInputMasses.right_mass_same_Y C₁ W Y]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < sigma i
  · simp [hi]
  · have hs0 : sigma i=0 := le_antisymm (le_of_not_gt hi) (hs i)
    have hdiag := right_diagonal_zero_of_zero_partner C₁ W Y i (hzero i hs0)
    simpa [hi, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hdiag

end C149.DRE45PositiveRightMass
