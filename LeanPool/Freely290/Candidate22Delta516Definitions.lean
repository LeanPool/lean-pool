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

/-! # Candidate 22 delta 516 definitions

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 delta 516 computation. -/
def candidate22Delta516Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -3], ![0, 2, -2, -1], ![0, 0, 5, 3], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 delta 516 change computation. -/
def candidate22Delta516Change : Fin 11 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![5, 2, 7, -3], ![0, -1, 4, 19], ![0, -1, 4, -6], ![0, 2, 2, 2]],
    ![![5, 2, -7, -3], ![0, -1, -4, 19], ![0, -1, -4, -6], ![0, 2, -2, 2]],
    ![![1, 2, 11, 3], ![2, -1, 2, -19], ![2, -1, 2, 6], ![1, 2, 1, -2]],
    ![![2, 5, -7, -3], ![-1, 0, -4, 19], ![-1, 0, -4, -6], ![2, 0, -2, 2]],
    ![![2, 1, -11, 3], ![-1, 2, -2, -19], ![-1, 2, -2, 6], ![2, 1, -1, -2]],
    ![![1, -2, -11, -3], ![2, 1, -2, 19], ![2, 1, -2, -6], ![1, -2, -1, 2]],
    ![![2, -1, 11, 3], ![-1, -2, 2, -19], ![-1, -2, 2, 6], ![2, -1, 1, -2]],
    ![![2, 5, 7, 3], ![-1, 0, 4, -19], ![-1, 0, 4, 6], ![2, 0, 2, -2]],
    ![![5, 2, -7, 3], ![0, -1, -4, -19], ![0, -1, -4, 6], ![0, 2, -2, -2]],
    ![![1, -2, 11, 3], ![2, 1, 2, -19], ![2, 1, 2, 6], ![1, -2, 1, -2]],
    ![![2, 5, -7, 3], ![-1, 0, -4, -19], ![-1, 0, -4, 6], ![2, 0, -2, -2]]]

end Freely290
