/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26OrdinarySharedWindow137Slices00

/-! # Candidate 26 ordinary shared window 137 initial

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26OrdinarySharedWindow137Finite :
    ∀ k : Fin 2,
      SplitPrimeSliceCovered candidate26OrdinarySharedWindow137C false 1048576 1299480
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate26OrdinarySharedWindow137Slice000
  · exact candidate26OrdinarySharedWindow137Slice001

end Freely290
