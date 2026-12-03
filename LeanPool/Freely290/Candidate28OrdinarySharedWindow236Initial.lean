/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinarySharedWindow236Slices00

/-! # Candidate 28 ordinary shared window 236 initial

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinarySharedWindow236Finite :
    ∀ k : Fin 2,
      SplitPrimeSliceCovered candidate28OrdinarySharedWindow236C false 1048576 1303400
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate28OrdinarySharedWindow236Slice000
  · exact candidate28OrdinarySharedWindow236Slice001

end Freely290
