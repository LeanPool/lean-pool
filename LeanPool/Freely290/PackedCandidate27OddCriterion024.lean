/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27OddCriterion024
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 odd criterion 024 -/


@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 odd criterion 024 mask. -/
def packedCandidate27OddCriterion024Mask : ℕ :=
  0x800
private theorem packedCandidate27OddCriterion024Checked :
    packedCandidate27OddCriterion024Mask = normResidueBits [11] := by decide +kernel

/-- The packed candidate 27 odd criterion 024 data used in the quadratic-form certificates. -/
def packedCandidate27OddCriterion024 :
    DetSeventyFourLocalCriterion candidate27ParityMatrix 24
    where
  good := packedNormResidueGood packedCandidate27OddCriterion024Mask 24
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OddCriterion024.family ?_ h
    change PrimeCosetLocalGood _ 24 (n : ℤ) = true
    rw [← packedNormResidueGood_eq _ packedCandidate27OddCriterion024Checked 24 (n : ℤ)]
    exact hg

end Freely290
