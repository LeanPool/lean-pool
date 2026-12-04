/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27LargeSlice932Slices00
public import LeanPool.Freely290.Candidate27LargeSlice932Slices01
public import LeanPool.Freely290.Candidate27LargeSlice932Slices02

/-! # Candidate 27 large slice 932 initial

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27LargeSlice932Finite :
    ∀ k : Fin 9,
      SplitPrimeSliceCovered candidate27LargeSlice932C false 1048576 8470121 k.val :=
  by
  intro k
  fin_cases k
  · exact candidate27LargeSlice932Slice000
  · exact candidate27LargeSlice932Slice001
  · exact candidate27LargeSlice932Slice002
  · exact candidate27LargeSlice932Slice003
  · exact candidate27LargeSlice932Slice004
  · exact candidate27LargeSlice932Slice005
  · exact candidate27LargeSlice932Slice006
  · exact candidate27LargeSlice932Slice007
  · exact candidate27LargeSlice932Slice008

end Freely290
