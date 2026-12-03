/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27OrdinaryCriterion054
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 ordinary criterion 054 -/


@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 ordinary criterion 054 mask. -/
def packedCandidate27OrdinaryCriterion054Mask : ℕ :=
  0x1
private theorem packedCandidate27OrdinaryCriterion054Checked :
    packedCandidate27OrdinaryCriterion054Mask = normResidueBits [0] := by decide +kernel

/-- The packed candidate 27 ordinary criterion 054 data used in the quadratic-form certificates.
-/
def packedCandidate27OrdinaryCriterion054 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 9
    where
  good := packedNormResidueGood packedCandidate27OrdinaryCriterion054Mask 9
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OrdinaryCriterion054.family ?_ h
    change PrimeCosetLocalGood _ 9 (n : ℤ) = true
    rw [←
      packedNormResidueGood_eq _ packedCandidate27OrdinaryCriterion054Checked 9 (n : ℤ)]
    exact hg

end Freely290
