/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta468BDefinitions

/-! # Candidate 22 delta 468 bpalette check

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

theorem candidate22Delta468BChange_checked (i : Fin 30) :
    scaledMatrixTransferCheck candidate22Delta468BMatrix
        (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneOneTwo) 1 26)
        (candidate22Delta468BChange i) 9 =
      true :=
  by fin_cases i <;> decide +kernel

end Freely290
