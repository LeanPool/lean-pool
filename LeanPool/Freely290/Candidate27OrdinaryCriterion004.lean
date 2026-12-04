/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourShiftOptions
public import LeanPool.Freely290.PrimeCosetRefinedTransfer

/-! # Candidate 27 ordinary criterion 004

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section

namespace Freely290

/-- The candidate 27 ordinary criterion 004 data used in the quadratic-form certificates. -/
def candidate27OrdinaryCriterion004 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 4
    where
  good x := decide (x % 4 = 0 ∨ x % 4 = 3)
  congr x y h := congrArg (fun r : ℤ ↦ decide (r = 0 ∨ r = 3)) h
  family {n} hg
    h := by
    rcases h with h | h
    · exact h
    · have hz : (n : ℤ) % 4 = 0 ∨ (n : ℤ) % 4 = 3 := of_decide_eq_true hg
      exact
        oneTwoFiveNeighborThirtySeven_represents_of_twoTwoThreeCrossThirtySeven h
          (by exact_mod_cast hz)

end Freely290
