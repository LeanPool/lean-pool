/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices00
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices01
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices02
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices03
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices04
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices05
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices06
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices07
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices08
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices09
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices10
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150Slices11

/-! # Candidate 28 ordinary shared window 150 initial

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinarySharedWindow150Finite :
    ∀ k : Fin 34,
      SplitPrimeSliceCovered candidate28OrdinarySharedWindow150C false 1048576 35588520
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate28OrdinarySharedWindow150Slice000
  · exact candidate28OrdinarySharedWindow150Slice001
  · exact candidate28OrdinarySharedWindow150Slice002
  · exact candidate28OrdinarySharedWindow150Slice003
  · exact candidate28OrdinarySharedWindow150Slice004
  · exact candidate28OrdinarySharedWindow150Slice005
  · exact candidate28OrdinarySharedWindow150Slice006
  · exact candidate28OrdinarySharedWindow150Slice007
  · exact candidate28OrdinarySharedWindow150Slice008
  · exact candidate28OrdinarySharedWindow150Slice009
  · exact candidate28OrdinarySharedWindow150Slice010
  · exact candidate28OrdinarySharedWindow150Slice011
  · exact candidate28OrdinarySharedWindow150Slice012
  · exact candidate28OrdinarySharedWindow150Slice013
  · exact candidate28OrdinarySharedWindow150Slice014
  · exact candidate28OrdinarySharedWindow150Slice015
  · exact candidate28OrdinarySharedWindow150Slice016
  · exact candidate28OrdinarySharedWindow150Slice017
  · exact candidate28OrdinarySharedWindow150Slice018
  · exact candidate28OrdinarySharedWindow150Slice019
  · exact candidate28OrdinarySharedWindow150Slice020
  · exact candidate28OrdinarySharedWindow150Slice021
  · exact candidate28OrdinarySharedWindow150Slice022
  · exact candidate28OrdinarySharedWindow150Slice023
  · exact candidate28OrdinarySharedWindow150Slice024
  · exact candidate28OrdinarySharedWindow150Slice025
  · exact candidate28OrdinarySharedWindow150Slice026
  · exact candidate28OrdinarySharedWindow150Slice027
  · exact candidate28OrdinarySharedWindow150Slice028
  · exact candidate28OrdinarySharedWindow150Slice029
  · exact candidate28OrdinarySharedWindow150Slice030
  · exact candidate28OrdinarySharedWindow150Slice031
  · exact candidate28OrdinarySharedWindow150Slice032
  · exact candidate28OrdinarySharedWindow150Slice033

end Freely290
