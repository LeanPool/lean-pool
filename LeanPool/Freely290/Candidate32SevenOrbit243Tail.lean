/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32SevenCosetTail

/-! # Candidate 32 seven orbit 243 tail

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The finite indices used in the candidate 32 seven orbit 243 table. -/
def candidate32SevenOrbit243Code : OneTwoFiveNeighborThirtyTwoUpgradeCode :=
  (7, 5, 9)

/-- The integral matrix for the candidate 32 seven orbit 243 computation. -/
abbrev candidate32SevenOrbit243Matrix :=
  oneTwoFiveNeighborThirtyTwoUpgradeMatrix candidate32SevenOrbit243Code

/-- The candidate 32 seven orbit 243 shift entry in the finite verification table. -/
def candidate32SevenOrbit243Shift : Fin 84 → ℕ :=
  Fin.append
    (Fin.append
      (Fin.append
        (![1, 2, 1, 1, 1, 1, 1, 1, 1, 2])
        (![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]))
      (Fin.append
        (![1, 3, 1, 1, 1, 1, 1, 1, 1, 2])
        (![1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1])))
    (Fin.append
      (Fin.append
        (![1, 1, 1, 2, 1, 1, 1, 1, 1, 1])
        (![1, 1, 3, 1, 1, 2, 2, 1, 1, 2, 1]))
      (Fin.append
        (![1, 1, 1, 2, 1, 1, 1, 1, 1, 1])
        (![2, 1, 1, 1, 1, 3, 1, 1, 1, 3, 1])))

/-- The candidate 32 seven orbit 243 tail entry in the finite verification table. -/
def candidate32SevenOrbit243Tail :
    PeriodicShiftTailRepresentation candidate32SevenOrbit243Matrix :=
  candidate32SevenPrimitiveTail candidate32SevenOrbit243Code 1 1079 ![0, -19, -11]
    (by decide +kernel) candidate32SevenOrbit243Shift (by decide +kernel)

end Freely290
