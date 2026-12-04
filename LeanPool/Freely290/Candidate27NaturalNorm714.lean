/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion714
public import LeanPool.Freely290.PeriodicUnitPullback

/-! # Candidate 27 natural norm 714

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 natural norm 714 word. -/
def candidate27NaturalNorm714Word : ℕ :=
  freelyPackedNat%[
      0x400082014084180000c12404,
      0x8128000901820205005020908244800a24801001040108104141220009125068
    ]
theorem candidate27NaturalNorm714Valid (x : ℕ) :
    candidate27NaturalNorm714Word.testBit (x % 357) =
      packedCandidate27OrdinaryCriterion714.good (1 * (x : ℤ)) :=
  by
  change
    candidate27NaturalNorm714Word.testBit (x % 357) =
      (freelyPackedNat%[
          0x400082014084180000c12404,
          0x8128000901820205005020908244800a24801001040108104141220009125068
        ] :
            ℕ).testBit
        (((1 * (x : ℤ)) % 357).toNat)
  have he : (((1 * (x : ℤ)) % 357).toNat) = (1 * x) % 357 :=
    by
    change (((((1 : ℕ) : ℤ) * (x : ℤ)) % ((357 : ℕ) : ℤ)).toNat) = _
    rw [← Nat.cast_mul]
    exact Int.toNat_emod (Int.natCast_nonneg _) (by decide)
  rw [he]; simp only [one_mul, candidate27NaturalNorm714Word]

end Freely290
