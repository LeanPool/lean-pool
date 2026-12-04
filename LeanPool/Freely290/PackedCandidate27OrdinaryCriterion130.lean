/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27OrdinaryCriterion130
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 ordinary criterion 130 -/


@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 ordinary criterion 130 mask. -/
def packedCandidate27OrdinaryCriterion130Mask : ℕ :=
  0x9614a0231014a1a4
private theorem packedCandidate27OrdinaryCriterion130Checked :
    packedCandidate27OrdinaryCriterion130Mask =
      normResidueBits
        [2, 5, 7, 8, 13, 15, 18, 20, 28, 32, 33, 37, 45, 47, 50, 52, 57, 58, 60, 63] :=
  by decide +kernel

/-- The packed candidate 27 ordinary criterion 130 data used in the quadratic-form certificates.
-/
def packedCandidate27OrdinaryCriterion130 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 65
    where
  good := packedNormResidueGood packedCandidate27OrdinaryCriterion130Mask 65
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OrdinaryCriterion130.family ?_ h
    change PrimeCosetLocalGood _ 65 (n : ℤ) = true
    rw [←
      packedNormResidueGood_eq _ packedCandidate27OrdinaryCriterion130Checked 65 (n : ℤ)]
    exact hg

end Freely290
