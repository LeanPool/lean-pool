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

/-! # Candidate 22 delta 768 definitions

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 delta 768 computation. -/
def candidate22Delta768Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, 0], ![0, 2, -2, -1], ![0, 0, 5, 0], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 delta 768 change computation. -/
def candidate22Delta768Change : Fin 18 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![4, 8, 2, -1], ![0, 0, 8, -4], ![4, 0, 2, -1], ![0, 0, 4, 2]],
    ![![8, 4, 2, 1], ![0, 0, 8, 4], ![0, 4, 2, 1], ![0, 0, 4, -2]],
    ![![1, 1, 7, -8], ![-4, 4, 4, 0], ![1, 1, 7, 0], ![-2, -2, 2, 0]],
    ![![1, -1, 7, -8], ![-4, -4, 4, 0], ![1, -1, 7, 0], ![-2, 2, 2, 0]],
    ![![1, 8, 7, -1], ![-4, 0, 4, -4], ![1, 0, 7, -1], ![-2, 0, 2, 2]],
    ![![1, 8, -7, 1], ![-4, 0, -4, 4], ![1, 0, -7, 1], ![-2, 0, -2, -2]],
    ![![1, 8, 5, -3], ![4, 0, -4, -4], ![1, 0, 5, -3], ![-2, 0, -2, -2]],
    ![![1, 8, -5, 3], ![4, 0, 4, 4], ![1, 0, -5, 3], ![-2, 0, 2, 2]],
    ![![1, 3, 5, -8], ![4, 4, -4, 0], ![1, 3, 5, 0], ![-2, 2, -2, 0]],
    ![![1, -3, 5, -8], ![4, -4, -4, 0], ![1, -3, 5, 0], ![-2, -2, -2, 0]],
    ![![1, 4, 2, -8], ![4, 0, 8, 0], ![1, 4, 2, 0], ![-2, 0, 4, 0]],
    ![![1, 8, -2, -4], ![4, 0, -8, 0], ![1, 0, -2, -4], ![-2, 0, -4, 0]],
    ![![4, 1, 2, -8], ![0, 4, 8, 0], ![4, 1, 2, 0], ![0, -2, 4, 0]],
    ![![4, 1, -2, -8], ![0, 4, -8, 0], ![4, 1, -2, 0], ![0, -2, -4, 0]],
    ![![8, 1, 7, -1], ![0, -4, 4, -4], ![0, 1, 7, -1], ![0, -2, 2, 2]],
    ![![8, 1, 7, 1], ![0, -4, 4, 4], ![0, 1, 7, 1], ![0, -2, 2, -2]],
    ![![8, 1, -5, -3], ![0, 4, 4, -4], ![0, 1, -5, -3], ![0, -2, 2, -2]],
    ![![8, 1, -5, 3], ![0, 4, 4, 4], ![0, 1, -5, 3], ![0, -2, 2, 2]]]

end Freely290
