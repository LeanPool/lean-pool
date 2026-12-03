/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion390
public import LeanPool.Freely290.PeriodicUnitPullback

/-! # Candidate 27 natural norm 390

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 natural norm 390 word. -/
def candidate27NaturalNorm390Word : ℕ :=
  0x25853a09e417286912cab4846326963dade34b2631096a9a5
theorem candidate27NaturalNorm390Valid (x : ℕ) :
    candidate27NaturalNorm390Word.testBit (x % 195) =
      packedCandidate27OrdinaryCriterion390.good (1 * (x : ℤ)) :=
  by
  change
    candidate27NaturalNorm390Word.testBit (x % 195) =
      (0x25853a09e417286912cab4846326963dade34b2631096a9a5 : ℕ).testBit
        (((1 * (x : ℤ)) % 195).toNat)
  have he : (((1 * (x : ℤ)) % 195).toNat) = (1 * x) % 195 :=
    by
    change (((((1 : ℕ) : ℤ) * (x : ℤ)) % ((195 : ℕ) : ℤ)).toNat) = _
    rw [← Nat.cast_mul]
    exact Int.toNat_emod (Int.natCast_nonneg _) (by decide)
  rw [he]; simp only [one_mul, candidate27NaturalNorm390Word]

end Freely290
