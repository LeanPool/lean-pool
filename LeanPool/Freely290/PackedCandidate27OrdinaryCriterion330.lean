/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27OrdinaryCriterion330
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 ordinary criterion 330 -/


@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 ordinary criterion 330 mask. -/
def packedCandidate27OrdinaryCriterion330Mask : ℕ :=
  0x4100920104024804900820124024804900820104
private theorem packedCandidate27OrdinaryCriterion330Checked :
    packedCandidate27OrdinaryCriterion330Mask =
      normResidueBits
        [2, 8, 17, 23, 32, 35, 38, 47, 50, 53, 62, 65, 68, 77, 83, 92, 95, 98, 107, 110,
          113, 122, 128, 137, 140, 143, 152, 158] :=
  by decide +kernel

/-- The packed candidate 27 ordinary criterion 330 data used in the quadratic-form certificates.
-/
def packedCandidate27OrdinaryCriterion330 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 165
    where
  good := packedNormResidueGood packedCandidate27OrdinaryCriterion330Mask 165
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OrdinaryCriterion330.family ?_ h
    change PrimeCosetLocalGood _ 165 (n : ℤ) = true
    rw [←
      packedNormResidueGood_eq _ packedCandidate27OrdinaryCriterion330Checked 165 (n : ℤ)]
    exact hg

end Freely290
