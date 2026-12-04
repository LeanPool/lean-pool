/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32SevenTransferCore

/-! # Candidate 32 seven transfer two

Finite checks and representation data for escalation candidate 32.
-/

@[expose] public section
namespace Freely290

private theorem c32SevenTwoSlice0 : ∀ v : Fin 3 → Fin 2, v 0 = 0 → True →
    ∀ i, candidate32SevenTwoAllows (candidate32SevenTwoClass v) i = true →
    residueDivisibilityCheck (candidate32SevenFrames i) 2 (residueVector v) = true := by
  decide +kernel

private theorem c32SevenTwoSlice1 : ∀ v : Fin 3 → Fin 2, v 0 = 1 → True →
    ∀ i, candidate32SevenTwoAllows (candidate32SevenTwoClass v) i = true →
    residueDivisibilityCheck (candidate32SevenFrames i) 2 (residueVector v) = true := by
  decide +kernel

theorem candidate32SevenTwoChecked : ∀ v : Fin 3 → Fin 2, True →
    ∀ i, candidate32SevenTwoAllows (candidate32SevenTwoClass v) i = true →
    residueDivisibilityCheck (candidate32SevenFrames i) 2 (residueVector v) = true := by
  intro v
  have h : v 0 = 0 ∨ v 0 = 1 := by
    have h : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    exact h (v 0)
  rcases h with h | h
  · exact c32SevenTwoSlice0 v h
  · exact c32SevenTwoSlice1 v h

end Freely290
