/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion1190
public import LeanPool.Freely290.PeriodicUnitPullback

/-! # Candidate 27 normalized norm 1190

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 normalized norm 1190 word. -/
def candidate27NormalizedNorm1190Word : ℕ :=
  freelyPackedNat%[
      0x10003080400006100020,
      0x0880210c00004021802100042004601002008c20008001004200001008410044,
      0x110840080000000108402080020880200401100200040210c001000018021088
    ]
theorem candidate27NormalizedNorm1190Valid (x : ℕ) :
    candidate27NormalizedNorm1190Word.testBit (x % 595) =
      packedCandidate27OrdinaryCriterion1190.good (1369 * (x : ℤ)) :=
  by
  change
    candidate27NormalizedNorm1190Word.testBit (x % 595) =
      (freelyPackedNat%[
          0x10003080400006100020,
          0x0880210c00004021802100042004601002008c20008001004200001008410044,
          0x110840080000000108402080020880200401100200040210c001000018021088
        ] :
            ℕ).testBit
        (((1369 * (x : ℤ)) % 595).toNat)
  have he : (((1369 * (x : ℤ)) % 595).toNat) = (1369 * x) % 595 :=
    by
    change (((((1369 : ℕ) : ℤ) * (x : ℤ)) % ((595 : ℕ) : ℤ)).toNat) = _
    rw [← Nat.cast_mul]
    exact Int.toNat_emod (Int.natCast_nonneg _) (by decide)
  rw [he,
    show
      (freelyPackedNat%[
          0x10003080400006100020,
          0x0880210c00004021802100042004601002008c20008001004200001008410044,
          0x110840080000000108402080020880200401100200040210c001000018021088
        ] :
          ℕ) =
        normResidueBits
          [3, 7, 12, 17, 27, 28, 48, 62, 63, 68, 73, 82, 97, 108, 112, 122, 133, 143, 147,
            153, 167, 173, 182, 187, 192, 227, 238, 243, 248, 252, 258, 262, 272, 278,
            283, 292, 313, 318, 328, 343, 357, 362, 363, 367, 377, 388, 397, 398, 402,
            413, 418, 432, 437, 447, 448, 453, 462, 482, 483, 488, 493, 503, 507, 517,
            532, 537, 538, 558, 567, 572, 573, 588]
      by decide +kernel,
    normResidueBits_testBit]
  apply
    unitPullback_testBit (a := 1369) (b := 359) (by decide)
      [3, 7, 12, 17, 27, 28, 48, 62, 63, 68, 73, 82, 97, 108, 112, 122, 133, 143, 147,
        153, 167, 173, 182, 187, 192, 227, 238, 243, 248, 252, 258, 262, 272, 278, 283,
        292, 313, 318, 328, 343, 357, 362, 363, 367, 377, 388, 397, 398, 402, 413, 418,
        432, 437, 447, 448, 453, 462, 482, 483, 488, 493, 503, 507, 517, 532, 537, 538,
        558, 567, 572, 573, 588]
      _ (by decide +kernel)
  intro v hv
  exact
    of_decide_eq_true
      (List.all_eq_true.mp
        (by decide +kernel :
          ([3, 7, 12, 17, 27, 28, 48, 62, 63, 68, 73, 82, 97, 108, 112, 122, 133, 143,
                    147, 153, 167, 173, 182, 187, 192, 227, 238, 243, 248, 252, 258, 262,
                    272, 278, 283, 292, 313, 318, 328, 343, 357, 362, 363, 367, 377, 388,
                    397, 398, 402, 413, 418, 432, 437, 447, 448, 453, 462, 482, 483, 488,
                    493, 503, 507, 517, 532, 537, 538, 558, 567, 572, 573, 588] :
                  List ℕ).all
              (fun z ↦ decide (z < 595)) =
            true)
        v hv)

end Freely290
