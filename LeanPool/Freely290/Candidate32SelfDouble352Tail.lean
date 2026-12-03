/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32SelfDoubleTail

/-! # Candidate 32 self double 352 tail

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The finite indices used in the candidate 32 self double 352 table. -/
def candidate32SelfDouble352Code : OneTwoFiveNeighborThirtyTwoUpgradeCode :=
  (6, 7, 10)

/-- The integral matrix for the candidate 32 self double 352 computation. -/
abbrev candidate32SelfDouble352Matrix :=
  oneTwoFiveNeighborThirtyTwoUpgradeMatrix candidate32SelfDouble352Code

/-- The candidate 32 self double 352 shifts data used in the quadratic-form certificates. -/
def candidate32SelfDouble352Shifts : Fin 84 → ℕ :=
  Fin.append
    (Fin.append
      (Fin.append
        (![1, 2, 0, 1, 1, 1, 1, 1, 1, 1])
        (![1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1]))
      (Fin.append
        (![1, 0, 1, 1, 2, 1, 1, 1, 2, 1])
        (![1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1])))
    (Fin.append
      (Fin.append
        (![1, 1, 1, 1, 0, 1, 1, 2, 0, 1])
        (![1, 2, 1, 1, 1, 1, 0, 1, 1, 1, 1]))
      (Fin.append
        (![1, 1, 2, 1, 1, 1, 1, 0, 1, 1])
        (![1, 0, 1, 1, 2, 1, 1, 1, 1, 1, 1])))

/-- The candidate 32 self double 352 tail data used to prove representability. -/
def candidate32SelfDouble352Tail :
    PeriodicShiftTailRepresentation candidate32SelfDouble352Matrix :=
  candidate32SelfDoubleTail candidate32SelfDouble352Code 2 6279 ![-13, -24, -18]
    (by decide +kernel) candidate32SelfDouble352Shifts (by decide +kernel)
    ![![0, -2, 0, 2], ![1, 0, -1, 0], ![0, 0, -1, -1], ![0, 0, -1, 1]] (by decide +kernel)

end Freely290
