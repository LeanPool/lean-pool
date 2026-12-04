/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27LargeSlice447Slices00

/-! # Candidate 27 large slice 447 initial

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27LargeSlice447Finite :
    ∀ k : Fin 3,
      SplitPrimeSliceCovered candidate27LargeSlice447C false 1048576 2578301 k.val :=
  by
  intro k
  fin_cases k
  · exact candidate27LargeSlice447Slice000
  · exact candidate27LargeSlice447Slice001
  · exact candidate27LargeSlice447Slice002

end Freely290
