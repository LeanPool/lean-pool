/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32SevenCosetTail

/-! # Candidate 32 global shift 433 tail

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The finite indices used in the candidate 32 global shift 433 table. -/
def candidate32GlobalShift433Code : OneTwoFiveNeighborThirtyTwoUpgradeCode :=
  (6, 7, 18)

/-- The integral matrix for the candidate 32 global shift 433 computation. -/
abbrev candidate32GlobalShift433Matrix :=
  oneTwoFiveNeighborThirtyTwoUpgradeMatrix candidate32GlobalShift433Code

/-- The candidate 32 global shift 433 shift data used in the quadratic-form certificates. -/
def candidate32GlobalShift433Shift (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[1, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1] : Array (ℕ)).getD
        r.val 0
    else
      (#[1, 3, 1, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1] : Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1] : Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1] : Array (ℕ)).getD
        (r.val - 63) 0))

/-- The candidate 32 global shift 433 tail data used to prove representability. -/
def candidate32GlobalShift433Tail :
    PeriodicShiftTailRepresentation candidate32GlobalShift433Matrix :=
  candidate32SevenPrimitiveTail candidate32GlobalShift433Code 6 70239 ![-39, -56, 10]
    (by decide +kernel) candidate32GlobalShift433Shift (by decide +kernel)

end Freely290
