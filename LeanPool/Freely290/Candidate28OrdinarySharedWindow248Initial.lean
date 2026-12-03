/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinarySharedWindow248Slices00
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow248Slices01
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow248Slices02
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow248Slices03

/-! # Candidate 28 ordinary shared window 248 initial

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinarySharedWindow248Finite :
    ∀ k : Fin 12,
      SplitPrimeSliceCovered candidate28OrdinarySharedWindow248C false 1048576 12354750
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate28OrdinarySharedWindow248Slice000
  · exact candidate28OrdinarySharedWindow248Slice001
  · exact candidate28OrdinarySharedWindow248Slice002
  · exact candidate28OrdinarySharedWindow248Slice003
  · exact candidate28OrdinarySharedWindow248Slice004
  · exact candidate28OrdinarySharedWindow248Slice005
  · exact candidate28OrdinarySharedWindow248Slice006
  · exact candidate28OrdinarySharedWindow248Slice007
  · exact candidate28OrdinarySharedWindow248Slice008
  · exact candidate28OrdinarySharedWindow248Slice009
  · exact candidate28OrdinarySharedWindow248Slice010
  · exact candidate28OrdinarySharedWindow248Slice011

end Freely290
