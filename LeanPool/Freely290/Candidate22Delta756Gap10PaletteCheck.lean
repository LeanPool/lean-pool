/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta756Gap10Definitions

/-! # Candidate 22 delta 756 gap 10 palette check

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

theorem candidate22Delta756Gap10Change_checked (i : Fin 6) :
    scaledMatrixTransferCheck candidate22Delta756Gap10Matrix
        (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneTwoThree) 1 14)
        (candidate22Delta756Gap10Change i) 9 =
      true :=
  by fin_cases i <;> decide +kernel

end Freely290
