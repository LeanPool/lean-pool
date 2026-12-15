/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27OrdinaryCriterion2130
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 ordinary criterion 2130 -/

@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 ordinary criterion 2130 mask. -/
def packedCandidate27OrdinaryCriterion2130Mask : ℕ :=
  freelyPackedNat%[
      0x44b4896812,
      0x5221a04340868124220a0414096812c020a04b0082110d221a44908869105220,
      0xa4410086110c225a44940961125024804b4892910c024a4490896110c025a041,
      0x40829124225a0410892012d225844140861104024a0494086912422084490092,
      0x910402480434886810c225a04b0096110c224a4430086012c020844b00820105
    ]
private theorem packedCandidate27OrdinaryCriterion2130Checked :
    packedCandidate27OrdinaryCriterion2130Mask =
      normResidueBits
        candidate27KernelGrouped2130Genus1AcceptedResidues :=
  by decide +kernel

/-- The packed candidate 27 ordinary criterion 2130 data used in the quadratic-form certificates.
-/
def packedCandidate27OrdinaryCriterion2130 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 1065
    where
  good := packedNormResidueGood packedCandidate27OrdinaryCriterion2130Mask 1065
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OrdinaryCriterion2130.family ?_ h
    change PrimeCosetLocalGood _ 1065 (n : ℤ) = true
    rw [←
      packedNormResidueGood_eq _ packedCandidate27OrdinaryCriterion2130Checked 1065
        (n : ℤ)]
    exact hg

end Freely290
