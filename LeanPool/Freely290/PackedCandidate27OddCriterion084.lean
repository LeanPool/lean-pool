/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27OddCriterion084
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 odd criterion 084 -/


@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 odd criterion 084 mask. -/
def packedCandidate27OddCriterion084Mask : ℕ :=
  0x8080800080000000808000800000808080008
private theorem packedCandidate27OddCriterion084Checked :
    packedCandidate27OddCriterion084Mask =
      normResidueBits [3, 19, 27, 35, 59, 75, 83, 115, 131, 139, 147] :=
  by decide +kernel

/-- The packed candidate 27 odd criterion 084 data used in the quadratic-form certificates. -/
def packedCandidate27OddCriterion084 :
    DetSeventyFourLocalCriterion candidate27ParityMatrix 168
    where
  good := packedNormResidueGood packedCandidate27OddCriterion084Mask 168
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OddCriterion084.family ?_ h
    change PrimeCosetLocalGood _ 168 (n : ℤ) = true
    rw [← packedNormResidueGood_eq _ packedCandidate27OddCriterion084Checked 168 (n : ℤ)]
    exact hg

end Freely290
