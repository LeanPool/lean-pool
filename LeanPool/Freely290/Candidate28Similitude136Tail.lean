/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Similitude136Substitution

/-! # Candidate 28 similitude 136 tail

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 28 similitude 136 computation. -/
def candidate28Similitude136Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -2], ![0, 2, 0, -2], ![0, 0, 5, -7], ![0, 0, 0, 10]]

/-- The finite residue data for candidate 28 similitude 136. -/
def candidate28Similitude136Rows (r : Fin 196) : Fin 7 :=
  (#[2, 1, 0, 1, 0, 1, 0, 3, 0, 1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 5, 0, 1, 0, 1, 0, 1,
          6, 1, 0, 1, 0, 1, 0, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
          1, 4, 1, 0, 1, 0, 1, 0, 5, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1,
          0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 3, 0, 1, 0,
          1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 5, 0, 1, 0, 1, 0, 1, 6, 1, 0, 1, 0, 1, 0, 3, 0, 1,
          0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 1, 0, 1, 0, 1, 0, 5, 0,
          1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1,
          0, 1, 0, 1, 0, 1] :
        Array (Fin 7)).getD
    r.val 0

/-- The candidate 28 similitude 136 costs data used in the quadratic-form certificates. -/
def candidate28Similitude136Costs (r : Fin 196) : ℕ :=
  (#[0, 228, 0, 228, 0, 228, 0, 2048, 0, 228, 0, 228, 0, 228, 910, 228, 0, 228, 0, 228, 0,
          5688, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 2048, 0, 228, 0, 228,
          0, 228, 0, 228, 0, 228, 0, 228, 0, 0, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0,
          228, 0, 5688, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0,
          228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0,
          228, 0, 228, 0, 2048, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 5688,
          0, 228, 0, 228, 0, 228, 8190, 228, 0, 228, 0, 228, 0, 2048, 0, 228, 0, 228, 0,
          228, 0, 228, 0, 228, 0, 228, 0, 0, 0, 228, 0, 228, 0, 228, 3640, 228, 0, 228, 0,
          228, 0, 5688, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0,
          228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228, 0, 228] :
        Array ℕ).getD
    r.val 0

/-- The candidate 28 similitude 136 tail data used to prove representability. -/
def candidate28Similitude136Tail :
    PeriodicShiftTailRepresentation candidate28Similitude136Matrix :=
  multiplierRationalPeriodicTail 2 (by decide) (A' := candidate28Similitude136SubMatrix)
    (by decide +kernel) (oneTwoFiveNeighborEighteenPeriodic) candidate28Similitude136Sub
    196 (by decide) (by decide) (by decide) candidate28Similitude136Rows
    candidate28Similitude136Costs (by decide +kernel)

end Freely290
