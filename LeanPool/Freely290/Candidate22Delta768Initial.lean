/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate22Delta768Initial00

/-! # Candidate 22 delta 768 initial

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

theorem candidate22Delta768_all_blocks (b : Fin 1) (r : Fin 32)
    (hr : 32 * b.val + r.val ≤ 16) :
    Represents candidate22Delta768Matrix.toQuadraticForm' (32 * b.val + r.val) := by
  fin_cases b
  · exact candidate22Delta768Block000_represents r hr

theorem candidate22Delta768_represents_initial {n : ℕ} (hn : n ≤ 16) :
    Represents candidate22Delta768Matrix.toQuadraticForm' n := by
  let b : Fin 1 := ⟨n / 32, by omega⟩
  let r : Fin 32 := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
  have he : 32 * b.val + r.val = n := by dsimp [b, r]; omega
  simpa only [he] using candidate22Delta768_all_blocks b r (by omega)

end Freely290
