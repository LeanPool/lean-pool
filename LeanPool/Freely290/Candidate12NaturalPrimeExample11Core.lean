/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PrimeRegularQuaternaryCertificate

/-! # Candidate 12 natural prime example 11 core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 12 natural prime example 11 computation. -/
def candidate12NaturalPrimeExample11Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -2], ![0, 2, -1, -3], ![0, 0, 3, 4], ![0, 0, 0, 10]]

theorem candidate12NaturalPrimeExample11Tail_checked :
    primeRegularQuaternaryTailCheck candidate12NaturalPrimeExample11Matrix .nineteenUnion
        31 ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, -1], ![0, 0, 0, 2]] =
      true :=
  by decide +kernel

end Freely290
