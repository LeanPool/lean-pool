/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta420Definitions

/-! # Candidate 22 delta 420 palette check

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

theorem candidate22Delta420Change_checked (i : Fin 22) :
    scaledMatrixTransferCheck candidate22Delta420Matrix
        (scaledTernaryPlusMatrix oneOneTwoCrossMatrix 1 15) (candidate22Delta420Change i)
        16 =
      true :=
  by fin_cases i <;> decide +kernel

end Freely290
