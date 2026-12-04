/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresTail
public import LeanPool.Freely290.ScaledResidueTransfer
public import LeanPool.Freely290.RegularDiagonalPeriodic

/-! # Candidate 22 delta 528 definitions

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 delta 528 computation. -/
def candidate22Delta528Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -2], ![0, 2, -2, -3], ![0, 0, 5, 2], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 delta 528 change computation. -/
def candidate22Delta528Change : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![4, 0, 6, -28], ![0, 4, 4, -12], ![0, 0, 2, -36], ![0, 0, 4, 8]],
    ![![4, 2, 4, -38], ![0, 4, 4, 12], ![0, 2, 0, -30], ![0, 0, 4, -8]],
    ![![2, 1, 7, -61], ![0, -4, 4, -12], ![2, -1, 1, -3], ![0, 0, 4, 8]],
    ![![2, 1, -7, -61], ![0, -4, -4, -12], ![2, -1, -1, -3], ![0, 0, -4, 8]]]

end Freely290
