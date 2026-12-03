/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12RationalExample00Core

/-! # Generated candidate 12 rational example 00 initial

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 rational example 00 initial block 000 entry in the finite verification table.
-/
def candidate12RationalExample00InitialBlock000 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![1, -1, 0, 0], ![0, 0, -1, 0], ![2, 0, 0, 0],
    ![1, -1, -1, 0], ![0, 1, -1, 0], ![1, -2, 0, 0], ![3, -1, 0, 0], ![3, 0, 0, 0],
    ![0, -2, 0, -1], ![3, -2, 0, 0], ![0, -1, -2, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem candidate12RationalExample00InitialBlock000_checked :
    periodicTailInitialBlockCheck candidate12RationalExample00Matrix 12 0
        candidate12RationalExample00InitialBlock000 =
      true :=
  by decide +kernel

end Freely290
