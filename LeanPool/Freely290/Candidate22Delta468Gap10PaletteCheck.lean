/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta468Gap10Definitions

/-! # Candidate 22 delta 468 gap 10 palette check

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

theorem candidate22Delta468Gap10Change_checked (i : Fin 100) :
    scaledMatrixTransferCheck candidate22Delta468Gap10Matrix
        (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneOneTwo) 1 26)
        (candidate22Delta468Gap10Change i) 27 =
      true :=
  by fin_cases i <;> decide +kernel

end Freely290
