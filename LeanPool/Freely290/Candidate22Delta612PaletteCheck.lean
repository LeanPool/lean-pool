/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta612Definitions

/-! # Candidate 22 delta 612 palette check

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

theorem candidate22Delta612Change_checked (i : Fin 24) :
    scaledMatrixTransferCheck candidate22Delta612Matrix
        (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneOneThree) 1 51)
        (candidate22Delta612Change i) 12 =
      true :=
  by fin_cases i <;> decide +kernel

end Freely290
