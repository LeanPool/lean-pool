/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate22Delta468Gap10Initial00

/-! # Candidate 22 delta 468 gap 10 initial

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

theorem candidate22Delta468Gap10_all_blocks (b : Fin 14) (r : Fin 32)
    (hr : 32 * b.val + r.val ≤ 416) (hne : 32 * b.val + r.val ≠ 10) :
    Represents candidate22Delta468Gap10Matrix.toQuadraticForm' (32 * b.val + r.val) := by
  fin_cases b
  · exact candidate22Delta468Gap10Block000_represents r hr hne
  · exact candidate22Delta468Gap10Block001_represents r hr hne
  · exact candidate22Delta468Gap10Block002_represents r hr hne
  · exact candidate22Delta468Gap10Block003_represents r hr hne
  · exact candidate22Delta468Gap10Block004_represents r hr hne
  · exact candidate22Delta468Gap10Block005_represents r hr hne
  · exact candidate22Delta468Gap10Block006_represents r hr hne
  · exact candidate22Delta468Gap10Block007_represents r hr hne
  · exact candidate22Delta468Gap10Block008_represents r hr hne
  · exact candidate22Delta468Gap10Block009_represents r hr hne
  · exact candidate22Delta468Gap10Block010_represents r hr hne
  · exact candidate22Delta468Gap10Block011_represents r hr hne
  · exact candidate22Delta468Gap10Block012_represents r hr hne
  · exact candidate22Delta468Gap10Block013_represents r hr hne

theorem candidate22Delta468Gap10_represents_initial {n : ℕ} (hn : n ≤ 416) (hne : n ≠ 10) :
    Represents candidate22Delta468Gap10Matrix.toQuadraticForm' n := by
  let b : Fin 14 := ⟨n / 32, by omega⟩
  let r : Fin 32 := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
  have he : 32 * b.val + r.val = n := by dsimp [b, r]; omega
  simpa only [he] using candidate22Delta468Gap10_all_blocks b r (by omega) (by omega)

end Freely290
