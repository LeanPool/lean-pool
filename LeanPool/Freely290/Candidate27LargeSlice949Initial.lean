/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27LargeSlice949Slices00

/-! # Candidate 27 large slice 949 initial

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27LargeSlice949Finite :
    ∀ k : Fin 2,
      SplitPrimeSliceCovered candidate27LargeSlice949C false 1048576 1102725 k.val :=
  by
  intro k
  fin_cases k
  · exact candidate27LargeSlice949Slice000
  · exact candidate27LargeSlice949Slice001

end Freely290
