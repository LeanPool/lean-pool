/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27OddCriterion140
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 odd criterion 140 -/


@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 odd criterion 140 mask. -/
def packedCandidate27OddCriterion140Mask : ℕ :=
  0x8000808000800000808080008080008080808080800000808080800080808080008
private theorem packedCandidate27OddCriterion140Checked :
    packedCandidate27OddCriterion140Mask =
      normResidueBits
        [3, 19, 27, 35, 43, 59, 67, 75, 83, 107, 115, 123, 131, 139, 147, 163, 171, 187,
          195, 203, 227, 243, 251, 267] :=
  by decide +kernel

/-- The packed candidate 27 odd criterion 140 data used in the quadratic-form certificates. -/
def packedCandidate27OddCriterion140 :
    DetSeventyFourLocalCriterion candidate27ParityMatrix 280
    where
  good := packedNormResidueGood packedCandidate27OddCriterion140Mask 280
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OddCriterion140.family ?_ h
    change PrimeCosetLocalGood _ 280 (n : ℤ) = true
    rw [← packedNormResidueGood_eq _ packedCandidate27OddCriterion140Checked 280 (n : ℤ)]
    exact hg

end Freely290
