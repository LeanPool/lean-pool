/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Last216WindowSlices00
public import LeanPool.Freely290.Candidate28Last216WindowSlices01

/-! # Candidate 28 last 216 window initial

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28Last216WindowFinite :
    ∀ k : Fin 6,
      SplitPrimeSliceCovered candidate28Last216WindowC false 1048576 5793480 k.val :=
  by
  intro k
  fin_cases k
  · exact candidate28Last216WindowSlice000
  · exact candidate28Last216WindowSlice001
  · exact candidate28Last216WindowSlice002
  · exact candidate28Last216WindowSlice003
  · exact candidate28Last216WindowSlice004
  · exact candidate28Last216WindowSlice005

end Freely290
