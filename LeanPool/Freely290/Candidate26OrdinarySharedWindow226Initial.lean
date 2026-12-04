/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26OrdinarySharedWindow226Slices00

/-! # Candidate 26 ordinary shared window 226 initial

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26OrdinarySharedWindow226Finite :
    ∀ k : Fin 3,
      SplitPrimeSliceCovered candidate26OrdinarySharedWindow226C false 1048576 2154138
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate26OrdinarySharedWindow226Slice000
  · exact candidate26OrdinarySharedWindow226Slice001
  · exact candidate26OrdinarySharedWindow226Slice002

end Freely290
