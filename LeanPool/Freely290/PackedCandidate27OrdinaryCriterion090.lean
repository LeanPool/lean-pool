/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27OrdinaryCriterion090
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 ordinary criterion 090 -/


@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 ordinary criterion 090 mask. -/
def packedCandidate27OrdinaryCriterion090Mask : ℕ :=
  0x5108860305
private theorem packedCandidate27OrdinaryCriterion090Checked :
    packedCandidate27OrdinaryCriterion090Mask =
      normResidueBits [0, 2, 8, 9, 17, 18, 23, 27, 32, 36, 38] :=
  by decide +kernel

/-- The packed candidate 27 ordinary criterion 090 data used in the quadratic-form certificates.
-/
def packedCandidate27OrdinaryCriterion090 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 45
    where
  good := packedNormResidueGood packedCandidate27OrdinaryCriterion090Mask 45
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OrdinaryCriterion090.family ?_ h
    change PrimeCosetLocalGood _ 45 (n : ℤ) = true
    rw [←
      packedNormResidueGood_eq _ packedCandidate27OrdinaryCriterion090Checked 45 (n : ℤ)]
    exact hg

end Freely290
