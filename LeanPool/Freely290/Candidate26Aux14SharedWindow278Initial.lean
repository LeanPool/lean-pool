/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14SharedWindow278Slices00
public import LeanPool.Freely290.Candidate26Aux14SharedWindow278Slices01
public import LeanPool.Freely290.Candidate26Aux14SharedWindow278Slices02
public import LeanPool.Freely290.Candidate26Aux14SharedWindow278Slices03
public import LeanPool.Freely290.Candidate26Aux14SharedWindow278Slices04
public import LeanPool.Freely290.Candidate26Aux14SharedWindow278Slices05
public import LeanPool.Freely290.Candidate26Aux14SharedWindow278Slices06
public import LeanPool.Freely290.Candidate26Aux14SharedWindow278Slices07
public import LeanPool.Freely290.Candidate26Aux14SharedWindow278Slices08
public import LeanPool.Freely290.Candidate26Aux14SharedWindow278Slices09
public import LeanPool.Freely290.Candidate26Aux14SharedWindow278Slices10

/-! # Candidate 26 aux 14 shared window 278 initial

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26Aux14SharedWindow278Finite :
    ∀ k : Fin 33,
      SplitPrimeSliceCovered candidate26Aux14SharedWindow278C true 1048576 33915000
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate26Aux14SharedWindow278Slice000
  · exact candidate26Aux14SharedWindow278Slice001
  · exact candidate26Aux14SharedWindow278Slice002
  · exact candidate26Aux14SharedWindow278Slice003
  · exact candidate26Aux14SharedWindow278Slice004
  · exact candidate26Aux14SharedWindow278Slice005
  · exact candidate26Aux14SharedWindow278Slice006
  · exact candidate26Aux14SharedWindow278Slice007
  · exact candidate26Aux14SharedWindow278Slice008
  · exact candidate26Aux14SharedWindow278Slice009
  · exact candidate26Aux14SharedWindow278Slice010
  · exact candidate26Aux14SharedWindow278Slice011
  · exact candidate26Aux14SharedWindow278Slice012
  · exact candidate26Aux14SharedWindow278Slice013
  · exact candidate26Aux14SharedWindow278Slice014
  · exact candidate26Aux14SharedWindow278Slice015
  · exact candidate26Aux14SharedWindow278Slice016
  · exact candidate26Aux14SharedWindow278Slice017
  · exact candidate26Aux14SharedWindow278Slice018
  · exact candidate26Aux14SharedWindow278Slice019
  · exact candidate26Aux14SharedWindow278Slice020
  · exact candidate26Aux14SharedWindow278Slice021
  · exact candidate26Aux14SharedWindow278Slice022
  · exact candidate26Aux14SharedWindow278Slice023
  · exact candidate26Aux14SharedWindow278Slice024
  · exact candidate26Aux14SharedWindow278Slice025
  · exact candidate26Aux14SharedWindow278Slice026
  · exact candidate26Aux14SharedWindow278Slice027
  · exact candidate26Aux14SharedWindow278Slice028
  · exact candidate26Aux14SharedWindow278Slice029
  · exact candidate26Aux14SharedWindow278Slice030
  · exact candidate26Aux14SharedWindow278Slice031
  · exact candidate26Aux14SharedWindow278Slice032

end Freely290
