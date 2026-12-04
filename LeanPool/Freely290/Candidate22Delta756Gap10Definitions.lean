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
public import LeanPool.Freely290.OneTwoThreePeriodicDepth

/-! # Candidate 22 delta 756 gap 10 definitions

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 delta 756 gap 10 computation. -/
def candidate22Delta756Gap10Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -1], ![0, 2, -2, 0], ![0, 0, 5, 1], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 delta 756 gap 10 change computation. -/
def candidate22Delta756Gap10Change : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, 0, 15, -18], ![0, 9, 0, -9], ![0, 0, 0, -18], ![-3, 0, 3, 0]],
    ![![3, 0, -15, -18], ![0, 9, 0, -9], ![0, 0, 0, -18], ![-3, 0, -3, 0]],
    ![![9, 0, 3, -18], ![0, 9, 0, -9], ![0, 0, 0, -18], ![0, 0, 6, 0]],
    ![![1, 4, 15, -18], ![-6, 3, 0, -9], ![0, 0, 0, -18], ![-1, -4, 3, 0]],
    ![![1, 4, -15, -18], ![-6, 3, 0, -9], ![0, 0, 0, -18], ![-1, -4, -3, 0]],
    ![![5, 8, 9, -18], ![-3, -3, 9, -9], ![0, 0, 0, -18], ![-2, 4, 0, 0]]]

end Freely290
