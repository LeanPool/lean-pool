/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32SevenCosetTail

/-! # Candidate 32 seven orbit 282 tail

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The finite indices used in the candidate 32 seven orbit 282 table. -/
def candidate32SevenOrbit282Code : OneTwoFiveNeighborThirtyTwoUpgradeCode :=
  (3, 8, 12)

/-- The integral matrix for the candidate 32 seven orbit 282 computation. -/
abbrev candidate32SevenOrbit282Matrix :=
  oneTwoFiveNeighborThirtyTwoUpgradeMatrix candidate32SevenOrbit282Code

/-- The candidate 32 seven orbit 282 shift entry in the finite verification table. -/
def candidate32SevenOrbit282Shift : Fin 84 → ℕ :=
  Fin.append
    (Fin.append
      (Fin.append
        (![1, 1, 1, 2, 1, 1, 1, 1, 2, 1])
        (![1, 1, 2, 1, 1, 3, 1, 1, 1, 1, 1]))
      (Fin.append
        (![1, 1, 2, 2, 1, 1, 1, 1, 1, 1])
        (![1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1])))
    (Fin.append
      (Fin.append
        (![1, 1, 2, 1, 1, 3, 1, 1, 1, 2])
        (![1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1]))
      (Fin.append
        (![1, 1, 1, 1, 1, 2, 1, 1, 3, 2])
        (![1, 1, 3, 1, 1, 1, 1, 2, 1, 1, 1])))

/-- The candidate 32 seven orbit 282 tail entry in the finite verification table. -/
def candidate32SevenOrbit282Tail :
    PeriodicShiftTailRepresentation candidate32SevenOrbit282Matrix :=
  candidate32SevenPrimitiveTail candidate32SevenOrbit282Code 1 1261 ![-26, -8, -6]
    (by decide +kernel) candidate32SevenOrbit282Shift (by decide +kernel)

end Freely290
