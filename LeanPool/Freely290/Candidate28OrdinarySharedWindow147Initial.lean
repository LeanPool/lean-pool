/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinarySharedWindow147Slices00
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow147Slices01
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow147Slices02

/-! # Candidate 28 ordinary shared window 147 initial

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinarySharedWindow147Finite :
    ∀ k : Fin 7,
      SplitPrimeSliceCovered candidate28OrdinarySharedWindow147C false 1048576 7224750
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate28OrdinarySharedWindow147Slice000
  · exact candidate28OrdinarySharedWindow147Slice001
  · exact candidate28OrdinarySharedWindow147Slice002
  · exact candidate28OrdinarySharedWindow147Slice003
  · exact candidate28OrdinarySharedWindow147Slice004
  · exact candidate28OrdinarySharedWindow147Slice005
  · exact candidate28OrdinarySharedWindow147Slice006

end Freely290
