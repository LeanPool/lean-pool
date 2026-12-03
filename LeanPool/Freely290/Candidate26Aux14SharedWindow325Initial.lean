/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices00
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices01
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices02
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices03
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices04
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices05
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices06
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices07
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices08
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices09
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices10
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices11
public import LeanPool.Freely290.Candidate26Aux14SharedWindow325Slices12

/-! # Candidate 26 aux 14 shared window 325 initial

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26Aux14SharedWindow325Finite :
    ∀ k : Fin 38,
      SplitPrimeSliceCovered candidate26Aux14SharedWindow325C true 1048576 39716250
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate26Aux14SharedWindow325Slice000
  · exact candidate26Aux14SharedWindow325Slice001
  · exact candidate26Aux14SharedWindow325Slice002
  · exact candidate26Aux14SharedWindow325Slice003
  · exact candidate26Aux14SharedWindow325Slice004
  · exact candidate26Aux14SharedWindow325Slice005
  · exact candidate26Aux14SharedWindow325Slice006
  · exact candidate26Aux14SharedWindow325Slice007
  · exact candidate26Aux14SharedWindow325Slice008
  · exact candidate26Aux14SharedWindow325Slice009
  · exact candidate26Aux14SharedWindow325Slice010
  · exact candidate26Aux14SharedWindow325Slice011
  · exact candidate26Aux14SharedWindow325Slice012
  · exact candidate26Aux14SharedWindow325Slice013
  · exact candidate26Aux14SharedWindow325Slice014
  · exact candidate26Aux14SharedWindow325Slice015
  · exact candidate26Aux14SharedWindow325Slice016
  · exact candidate26Aux14SharedWindow325Slice017
  · exact candidate26Aux14SharedWindow325Slice018
  · exact candidate26Aux14SharedWindow325Slice019
  · exact candidate26Aux14SharedWindow325Slice020
  · exact candidate26Aux14SharedWindow325Slice021
  · exact candidate26Aux14SharedWindow325Slice022
  · exact candidate26Aux14SharedWindow325Slice023
  · exact candidate26Aux14SharedWindow325Slice024
  · exact candidate26Aux14SharedWindow325Slice025
  · exact candidate26Aux14SharedWindow325Slice026
  · exact candidate26Aux14SharedWindow325Slice027
  · exact candidate26Aux14SharedWindow325Slice028
  · exact candidate26Aux14SharedWindow325Slice029
  · exact candidate26Aux14SharedWindow325Slice030
  · exact candidate26Aux14SharedWindow325Slice031
  · exact candidate26Aux14SharedWindow325Slice032
  · exact candidate26Aux14SharedWindow325Slice033
  · exact candidate26Aux14SharedWindow325Slice034
  · exact candidate26Aux14SharedWindow325Slice035
  · exact candidate26Aux14SharedWindow325Slice036
  · exact candidate26Aux14SharedWindow325Slice037

end Freely290
