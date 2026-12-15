/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32ThreeShiftTail

/-! # Candidate 32 three shift orbit 353 tail

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The finite indices used in the candidate 32 three shift orbit 353 table. -/
def candidate32ThreeShiftOrbit353Code : OneTwoFiveNeighborThirtyTwoUpgradeCode :=
  (5, 8, 10)

/-- The integral matrix for the candidate 32 three shift orbit 353 computation. -/
abbrev candidate32ThreeShiftOrbit353Matrix :=
  oneTwoFiveNeighborThirtyTwoUpgradeMatrix candidate32ThreeShiftOrbit353Code

/-- The candidate 32 three shift orbit 353 shifts entry in the finite verification table. -/
def candidate32ThreeShiftOrbit353Shifts : Fin 169 → ℕ :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (![1, 1, 1, 1, 1, 2, 1, 1, 1, 1])
          (![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]))
        (Fin.append
          (![1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
          (![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])))
      (Fin.append
        (Fin.append
          (![1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
          (![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]))
        (Fin.append
          (![1, 1, 1, 1, 1, 1, 1, 2, 1, 1])
          (![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]))))
    (Fin.append
      (Fin.append
        (Fin.append
          (![1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
          (![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]))
        (Fin.append
          (![1, 1, 1, 1, 2, 1, 1, 1, 1, 1])
          (![1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1])))
      (Fin.append
        (Fin.append
          (![1, 1, 1, 1, 1, 1, 1, 1, 1, 2])
          (![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]))
        (Fin.append
          (![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
          (![1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1]))))

/-- The candidate 32 three shift orbit 353 tail entry in the finite verification table. -/
def candidate32ThreeShiftOrbit353Tail :
    PeriodicShiftTailRepresentation candidate32ThreeShiftOrbit353Matrix :=
  candidate32ThreeShiftTail candidate32ThreeShiftOrbit353Code 1 28 ![-3, -2, -2]
    (by decide +kernel) 169 (by decide) candidate32ThreeShiftOrbit353Shifts
    (by decide +kernel)

end Freely290
