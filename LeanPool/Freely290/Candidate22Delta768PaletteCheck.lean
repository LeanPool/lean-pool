/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta768Definitions

/-! # Candidate 22 delta 768 palette check

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

theorem candidate22Delta768Change_checked (i : Fin 18) :
    scaledMatrixTransferCheck candidate22Delta768Matrix
        (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneOneThree) 1 1)
        (candidate22Delta768Change i) 8 =
      true :=
  by fin_cases i <;> decide +kernel

end Freely290
