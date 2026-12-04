/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate22Delta672Initial00

/-! # Candidate 22 delta 672 initial

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

theorem candidate22Delta672_all_blocks (b : Fin 2) (r : Fin 32)
    (hr : 32 * b.val + r.val ≤ 56) :
    Represents candidate22Delta672Matrix.toQuadraticForm' (32 * b.val + r.val) := by
  fin_cases b
  · exact candidate22Delta672Block000_represents r hr
  · exact candidate22Delta672Block001_represents r hr

theorem candidate22Delta672_represents_initial {n : ℕ} (hn : n ≤ 56) :
    Represents candidate22Delta672Matrix.toQuadraticForm' n := by
  let b : Fin 2 := ⟨n / 32, by omega⟩
  let r : Fin 32 := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
  have he : 32 * b.val + r.val = n := by dsimp [b, r]; omega
  simpa only [he] using candidate22Delta672_all_blocks b r (by omega)

end Freely290
