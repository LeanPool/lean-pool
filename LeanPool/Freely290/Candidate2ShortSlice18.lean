/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate2ShortSlice17

/-! # Candidate 2 short slice 18

Finite checks and representation data for escalation candidate 2.
-/


@[expose] public section
namespace Freely290

theorem candidate2ShortSlice18 :
    ∀ b : Fin 19, ∀ c : Fin 25, candidate2ShortLookup 18 b c = true := by decide +kernel

end Freely290
