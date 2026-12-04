/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresTail
public import LeanPool.Freely290.ScaledResidueTransfer

/-! # Candidate 22 delta 384 bdefinitions

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 22 delta 384 b computation. -/
def candidate22Delta384BMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -2], ![0, 2, -2, -3], ![0, 0, 5, -1], ![0, 0, 0, 7]]

/-- The integral matrix for the candidate 22 delta 384 b change computation. -/
def candidate22Delta384BChange : Fin 17 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![8, 4, 6, -10], ![0, 4, 6, 6], ![0, 4, 2, -6], ![0, 0, 4, -4]],
    ![![8, 6, 4, -10], ![0, 6, 4, 6], ![0, 2, 4, -6], ![0, 4, 0, -4]],
    ![![6, 8, 4, -10], ![6, 0, 4, 6], ![2, 0, 4, -6], ![4, 0, 0, -4]],
    ![![4, 8, 6, 10], ![4, 0, 6, -6], ![4, 0, 2, 6], ![0, 0, 4, 4]],
    ![![1, 8, 1, -20], ![-3, 0, 5, -12], ![-1, 0, -1, -12], ![2, 0, 2, -8]],
    ![![3, 8, 7, -8], ![7, 0, 3, 0], ![1, 0, 5, 0], ![2, 0, 2, -8]],
    ![![6, 4, 8, 10], ![6, 4, 0, -6], ![2, 4, 0, 6], ![4, 0, 0, 4]],
    ![![1, 8, -1, -20], ![-3, 0, -5, -12], ![-1, 0, 1, -12], ![2, 0, -2, -8]],
    ![![3, 8, -7, -8], ![7, 0, -3, 0], ![1, 0, -5, 0], ![2, 0, -2, -8]],
    ![![1, 1, 8, -20], ![-3, 5, 0, -12], ![-1, -1, 0, -12], ![2, 2, 0, -8]],
    ![![1, -1, 8, -20], ![-3, -5, 0, -12], ![-1, 1, 0, -12], ![2, -2, 0, -8]],
    ![![8, 1, 1, -20], ![0, -3, 5, -12], ![0, -1, -1, -12], ![0, 2, 2, -8]],
    ![![8, 1, -1, -20], ![0, -3, -5, -12], ![0, -1, 1, -12], ![0, 2, -2, -8]],
    ![![8, 3, 7, -8], ![0, 7, 3, 0], ![0, 1, 5, 0], ![0, 2, 2, -8]],
    ![![8, 3, -7, -8], ![0, 7, -3, 0], ![0, 1, -5, 0], ![0, 2, -2, -8]],
    ![![3, 7, 8, -8], ![7, 3, 0, 0], ![1, 5, 0, 0], ![2, 2, 0, -8]],
    ![![3, -7, 8, -8], ![7, -3, 0, 0], ![1, -5, 0, 0], ![2, -2, 0, -8]]]

end Freely290
