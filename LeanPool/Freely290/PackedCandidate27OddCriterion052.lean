/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27OddCriterion052
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 odd criterion 052 -/


@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 odd criterion 052 mask. -/
def packedCandidate27OddCriterion052Mask : ℕ :=
  0x8000800080800000000080800
private theorem packedCandidate27OddCriterion052Checked :
    packedCandidate27OddCriterion052Mask = normResidueBits [11, 19, 59, 67, 83, 99] := by
  decide +kernel

/-- The packed candidate 27 odd criterion 052 data used in the quadratic-form certificates. -/
def packedCandidate27OddCriterion052 :
    DetSeventyFourLocalCriterion candidate27ParityMatrix 104
    where
  good := packedNormResidueGood packedCandidate27OddCriterion052Mask 104
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OddCriterion052.family ?_ h
    change PrimeCosetLocalGood _ 104 (n : ℤ) = true
    rw [← packedNormResidueGood_eq _ packedCandidate27OddCriterion052Checked 104 (n : ℤ)]
    exact hg

end Freely290
