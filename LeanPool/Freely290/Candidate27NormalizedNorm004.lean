/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.PeriodicUnitPullback

/-! # Candidate 27 normalized norm 004

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 normalized norm 004 word. -/
def candidate27NormalizedNorm004Word : ℕ :=
  0x9
theorem candidate27NormalizedNorm004Valid (x : ℕ) :
    candidate27NormalizedNorm004Word.testBit (x % 4) =
      candidate27OrdinaryCriterion004.good (1369 * (x : ℤ)) :=
  by
  have he : (1369 * (x : ℤ)) % 4 = ((x % 4 : ℕ) : ℤ) := by omega
  change
    (9 : ℕ).testBit (x % 4) = decide ((1369 * (x : ℤ)) % 4 = 0 ∨ (1369 * (x : ℤ)) % 4 = 3)
  rw [he]
  exact
    (by decide +kernel :
        ∀ v : Fin 4, (9 : ℕ).testBit v.val = decide ((v.val : ℤ) = 0 ∨ (v.val : ℤ) = 3))
      ⟨x % 4, Nat.mod_lt _ (by decide)⟩

end Freely290
