/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14SharedWindow237Slices00

/-! # Candidate 26 aux 14 shared window 237 initial

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26Aux14SharedWindow237Finite :
    ∀ k : Fin 3,
      SplitPrimeSliceCovered candidate26Aux14SharedWindow237C true 1048576 2259096
        k.val :=
  by
  intro k
  fin_cases k
  · exact candidate26Aux14SharedWindow237Slice000
  · exact candidate26Aux14SharedWindow237Slice001
  · exact candidate26Aux14SharedWindow237Slice002

end Freely290
