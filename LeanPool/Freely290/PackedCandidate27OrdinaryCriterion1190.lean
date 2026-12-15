/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27OrdinaryCriterion1190
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 ordinary criterion 1190 -/

@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 ordinary criterion 1190 mask. -/
def packedCandidate27OrdinaryCriterion1190Mask : ℕ :=
  freelyPackedNat%[
      0x10003080400006100020,
      0x0880210c00004021802100042004601002008c20008001004200001008410044,
      0x110840080000000108402080020880200401100200040210c001000018021088
    ]
private theorem packedCandidate27OrdinaryCriterion1190Checked :
    packedCandidate27OrdinaryCriterion1190Mask =
      normResidueBits
        [3, 7, 12, 17, 27, 28, 48, 62, 63, 68, 73, 82, 97, 108, 112, 122, 133, 143, 147,
          153, 167, 173, 182, 187, 192, 227, 238, 243, 248, 252, 258, 262, 272, 278, 283,
          292, 313, 318, 328, 343, 357, 362, 363, 367, 377, 388, 397, 398, 402, 413, 418,
          432, 437, 447, 448, 453, 462, 482, 483, 488, 493, 503, 507, 517, 532, 537, 538,
          558, 567, 572, 573, 588] :=
  by decide +kernel

/-- The packed candidate 27 ordinary criterion 1190 data used in the quadratic-form certificates.
-/
def packedCandidate27OrdinaryCriterion1190 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 595
    where
  good := packedNormResidueGood packedCandidate27OrdinaryCriterion1190Mask 595
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OrdinaryCriterion1190.family ?_ h
    change PrimeCosetLocalGood _ 595 (n : ℤ) = true
    rw [←
      packedNormResidueGood_eq _ packedCandidate27OrdinaryCriterion1190Checked 595
        (n : ℤ)]
    exact hg

end Freely290
