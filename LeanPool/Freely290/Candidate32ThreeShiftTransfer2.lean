/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32ThreeShiftTransferCore

/-! # Candidate 32 three shift transfer 2

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

private theorem c32Three2Slice0 :
    ∀ v : Fin 3 → Fin 2,
      v 0 = 0 →
        True →
          ∀ i,
            candidate32ThreeAllows2 (candidate32ThreeClass2 v) i = true →
              residueDivisibilityCheck (candidate32ThreeFrames i) 2 (residueVector v) =
                true :=
  by decide +kernel

private theorem c32Three2Slice1 :
    ∀ v : Fin 3 → Fin 2,
      v 0 = 1 →
        True →
          ∀ i,
            candidate32ThreeAllows2 (candidate32ThreeClass2 v) i = true →
              residueDivisibilityCheck (candidate32ThreeFrames i) 2 (residueVector v) =
                true :=
  by decide +kernel

theorem candidate32ThreeChecked2 :
    ∀ v : Fin 3 → Fin 2,
      True →
        ∀ i,
          candidate32ThreeAllows2 (candidate32ThreeClass2 v) i = true →
            residueDivisibilityCheck (candidate32ThreeFrames i) 2 (residueVector v) =
              true :=
  by
  intro v
  have h : v 0 = 0 ∨ v 0 = 1 :=
    by
    have hh : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    exact hh (v 0)
  rcases h with h | h
  · exact c32Three2Slice0 v h
  · exact c32Three2Slice1 v h

end Freely290
