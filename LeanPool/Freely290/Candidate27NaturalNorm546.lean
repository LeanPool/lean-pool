/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion546
public import LeanPool.Freely290.PeriodicUnitPullback

/-! # Candidate 27 natural norm 546

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 natural norm 546 word. -/
def candidate27NaturalNorm546Word : ℕ :=
  0x8644d026942881a44f28385148924062871134a8c107025912808844b20785380965
theorem candidate27NaturalNorm546Valid (x : ℕ) :
    candidate27NaturalNorm546Word.testBit (x % 273) =
      packedCandidate27OrdinaryCriterion546.good (1 * (x : ℤ)) :=
  by
  change
    candidate27NaturalNorm546Word.testBit (x % 273) =
      (0x8644d026942881a44f28385148924062871134a8c107025912808844b20785380965 : ℕ).testBit
        (((1 * (x : ℤ)) % 273).toNat)
  have he : (((1 * (x : ℤ)) % 273).toNat) = (1 * x) % 273 :=
    by
    change (((((1 : ℕ) : ℤ) * (x : ℤ)) % ((273 : ℕ) : ℤ)).toNat) = _
    rw [← Nat.cast_mul]
    exact Int.toNat_emod (Int.natCast_nonneg _) (by decide)
  rw [he]; simp only [one_mul, candidate27NaturalNorm546Word]

end Freely290
