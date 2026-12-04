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
public import LeanPool.Freely290.RegularTernaryPeriodic

/-! # Candidate 22 delta 672 definitions

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 delta 672 computation. -/
def candidate22Delta672Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, 0], ![0, 2, -2, -1], ![0, 0, 5, -3], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 delta 672 change computation. -/
def candidate22Delta672Change : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![8, 0, 4, -16], ![0, 8, 4, -8], ![0, 0, 4, -16], ![0, 0, 8, 0]],
    ![![8, 4, 4, -12], ![0, -4, 4, -20], ![0, 4, 4, -12], ![0, 0, 8, 0]],
    ![![8, 6, 4, -2], ![0, 2, 4, -22], ![0, 6, 4, -2], ![0, 0, 8, 0]],
    ![![8, 5, 4, -9], ![0, 7, 4, 13], ![0, 5, 4, -9], ![0, 0, 8, 0]],
    ![![4, 9, 4, -19], ![4, 3, 4, 15], ![4, -1, 4, -5], ![0, 0, 8, 0]],
    ![![2, 1, 4, -33], ![6, -1, 4, 1], ![2, 5, 4, -5], ![0, 0, 8, 0]]]

end Freely290
