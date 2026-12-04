/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinarySharedWindow211Slices00
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow211Slices01
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow211Slices02
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow211Slices03
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow211Slices04

/-! # Candidate 28 ordinary shared window 211 initial

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinarySharedWindow211Finite :
    ∀ k : Fin 13,
      SplitPrimeSliceCovered candidate28OrdinarySharedWindow211C false 1048576 12621510
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate28OrdinarySharedWindow211Slice000
  · exact candidate28OrdinarySharedWindow211Slice001
  · exact candidate28OrdinarySharedWindow211Slice002
  · exact candidate28OrdinarySharedWindow211Slice003
  · exact candidate28OrdinarySharedWindow211Slice004
  · exact candidate28OrdinarySharedWindow211Slice005
  · exact candidate28OrdinarySharedWindow211Slice006
  · exact candidate28OrdinarySharedWindow211Slice007
  · exact candidate28OrdinarySharedWindow211Slice008
  · exact candidate28OrdinarySharedWindow211Slice009
  · exact candidate28OrdinarySharedWindow211Slice010
  · exact candidate28OrdinarySharedWindow211Slice011
  · exact candidate28OrdinarySharedWindow211Slice012

end Freely290
