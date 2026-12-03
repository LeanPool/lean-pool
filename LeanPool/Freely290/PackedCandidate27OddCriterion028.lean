/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27OddCriterion028
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 odd criterion 028 -/


@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 odd criterion 028 mask. -/
def packedCandidate27OddCriterion028Mask : ℕ :=
  0x8080008
private theorem packedCandidate27OddCriterion028Checked :
    packedCandidate27OddCriterion028Mask = normResidueBits [3, 19, 27] := by
  decide +kernel

/-- The packed candidate 27 odd criterion 028 data used in the quadratic-form certificates. -/
def packedCandidate27OddCriterion028 :
    DetSeventyFourLocalCriterion candidate27ParityMatrix 56
    where
  good := packedNormResidueGood packedCandidate27OddCriterion028Mask 56
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OddCriterion028.family ?_ h
    change PrimeCosetLocalGood _ 56 (n : ℤ) = true
    rw [← packedNormResidueGood_eq _ packedCandidate27OddCriterion028Checked 56 (n : ℤ)]
    exact hg

end Freely290
