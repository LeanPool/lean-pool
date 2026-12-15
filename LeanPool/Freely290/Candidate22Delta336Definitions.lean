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

/-! # Candidate 22 delta 336 definitions

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 delta 336 computation. -/
def candidate22Delta336Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, 0], ![0, 2, -2, -5], ![0, 0, 5, -1], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 delta 336 change computation. -/
def candidate22Delta336Change : Fin 10 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![8, 4, 4, -4], ![0, 4, 12, 12], ![0, 4, 4, -4], ![0, 0, 8, 0]],
    ![![4, 8, 4, -4], ![4, 0, 12, 12], ![4, 0, 4, -4], ![0, 0, 8, 0]],
    ![![8, 2, 4, -10], ![0, 6, 12, 2], ![0, 2, 4, -10], ![0, 0, 8, 0]],
    ![![2, 8, 4, -10], ![6, 0, 12, 2], ![2, 0, 4, -10], ![0, 0, 8, 0]],
    ![![4, 2, 14, -4], ![4, -6, 6, 12], ![4, -2, 2, -4], ![0, -4, 4, 0]],
    ![![2, 5, 13, -4], ![-6, 1, 9, 12], ![-2, -1, 7, -4], ![-4, 2, 2, 0]],
    ![![1, 8, 4, -11], ![-5, 0, 12, -9], ![1, 0, 4, -11], ![0, 0, 8, 0]],
    ![![1, 8, 4, 11], ![-5, 0, 12, 9], ![1, 0, 4, 11], ![0, 0, 8, 0]],
    ![![2, 5, -13, -4], ![-6, 1, -9, 12], ![-2, -1, -7, -4], ![-4, 2, -2, 0]],
    ![![2, 4, 14, -4], ![-6, 4, 6, 12], ![-2, 4, 2, -4], ![-4, 0, 4, 0]]]

end Freely290
