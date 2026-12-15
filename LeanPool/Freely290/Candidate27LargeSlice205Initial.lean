/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27LargeSlice205Slices00

/-! # Candidate 27 large slice 205 initial

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27LargeSlice205Finite :
    ∀ k : Fin 2,
      SplitPrimeSliceCovered candidate27LargeSlice205C false 1048576 1731658 k.val :=
  by
  intro k
  fin_cases k
  · exact candidate27LargeSlice205Slice000
  · exact candidate27LargeSlice205Slice001

end Freely290
