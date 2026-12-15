/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinarySharedWindow237Slices00

/-! # Candidate 28 ordinary shared window 237 initial

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinarySharedWindow237Finite :
    ∀ k : Fin 2,
      SplitPrimeSliceCovered candidate28OrdinarySharedWindow237C false 1048576 1304350
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate28OrdinarySharedWindow237Slice000
  · exact candidate28OrdinarySharedWindow237Slice001

end Freely290
