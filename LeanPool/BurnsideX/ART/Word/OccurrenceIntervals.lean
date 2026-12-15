/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Infix
public import Lean.Elab.Tactic.Omega

/-! # Literal witnesses for a bounded interval of positions -/

@[expose] public section

namespace ART

/-- An interval of list positions has literal context witnesses of exactly
the specified lengths. This uses existing list operations only. -/
theorem exists_literal_interval_decomposition {α : Type*} (w : List α) (s t : ℕ)
    (hst : s ≤ t) (ht : t ≤ w.length) :
    ∃ P u R : List α, w = P ++ u ++ R ∧ P.length = s ∧ u.length = t - s := by
  refine ⟨w.take s, (w.drop s).take (t - s), (w.drop s).drop (t - s), ?_, ?_, ?_⟩
  · simp only [List.append_assoc, List.take_append_drop]
  · simp only [List.length_take, min_eq_left (hst.trans ht)]
  · simp only [List.length_take, List.length_drop, min_eq_left (show t - s ≤ w.length - s by omega)]

end ART
