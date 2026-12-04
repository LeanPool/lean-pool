/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinarySharedWindow239Slices00

/-! # Candidate 28 ordinary shared window 239 initial

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinarySharedWindow239Finite :
    ∀ k : Fin 2,
      SplitPrimeSliceCovered candidate28OrdinarySharedWindow239C false 1048576 1318600
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate28OrdinarySharedWindow239Slice000
  · exact candidate28OrdinarySharedWindow239Slice001

end Freely290
