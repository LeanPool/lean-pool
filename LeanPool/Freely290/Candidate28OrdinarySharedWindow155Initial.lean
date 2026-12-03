/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinarySharedWindow155Slices00
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow155Slices01
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow155Slices02
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow155Slices03
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow155Slices04
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow155Slices05
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow155Slices06
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow155Slices07
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow155Slices08

/-! # Candidate 28 ordinary shared window 155 initial

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinarySharedWindow155Finite :
    ∀ k : Fin 26,
      SplitPrimeSliceCovered candidate28OrdinarySharedWindow155C false 1048576 26365920
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate28OrdinarySharedWindow155Slice000
  · exact candidate28OrdinarySharedWindow155Slice001
  · exact candidate28OrdinarySharedWindow155Slice002
  · exact candidate28OrdinarySharedWindow155Slice003
  · exact candidate28OrdinarySharedWindow155Slice004
  · exact candidate28OrdinarySharedWindow155Slice005
  · exact candidate28OrdinarySharedWindow155Slice006
  · exact candidate28OrdinarySharedWindow155Slice007
  · exact candidate28OrdinarySharedWindow155Slice008
  · exact candidate28OrdinarySharedWindow155Slice009
  · exact candidate28OrdinarySharedWindow155Slice010
  · exact candidate28OrdinarySharedWindow155Slice011
  · exact candidate28OrdinarySharedWindow155Slice012
  · exact candidate28OrdinarySharedWindow155Slice013
  · exact candidate28OrdinarySharedWindow155Slice014
  · exact candidate28OrdinarySharedWindow155Slice015
  · exact candidate28OrdinarySharedWindow155Slice016
  · exact candidate28OrdinarySharedWindow155Slice017
  · exact candidate28OrdinarySharedWindow155Slice018
  · exact candidate28OrdinarySharedWindow155Slice019
  · exact candidate28OrdinarySharedWindow155Slice020
  · exact candidate28OrdinarySharedWindow155Slice021
  · exact candidate28OrdinarySharedWindow155Slice022
  · exact candidate28OrdinarySharedWindow155Slice023
  · exact candidate28OrdinarySharedWindow155Slice024
  · exact candidate28OrdinarySharedWindow155Slice025

end Freely290
