/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27LargeSlice672Slices00
public import LeanPool.Freely290.Candidate27LargeSlice672Slices01
public import LeanPool.Freely290.Candidate27LargeSlice672Slices02

/-! # Candidate 27 large slice 672 initial

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27LargeSlice672Finite :
    ∀ k : Fin 7,
      SplitPrimeSliceCovered candidate27LargeSlice672C false 1048576 6294680 k.val :=
  by
  intro k
  fin_cases k
  · exact candidate27LargeSlice672Slice000
  · exact candidate27LargeSlice672Slice001
  · exact candidate27LargeSlice672Slice002
  · exact candidate27LargeSlice672Slice003
  · exact candidate27LargeSlice672Slice004
  · exact candidate27LargeSlice672Slice005
  · exact candidate27LargeSlice672Slice006

end Freely290
