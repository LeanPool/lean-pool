/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.Card
public import Lean.Elab.Tactic.Omega

/-! # Counting actual translated positions, without identifying trace words -/

@[expose] public section

namespace ART

/-- Distinct period indices have distinct physical starting positions.
Restricting those positions to an actual finite target set bounds their count. -/
theorem card_affine_positions_filter_le (indices targets : Finset ℕ)
    (offset period : ℕ) (hperiod : 0 < period) :
    (indices.filter (fun k => offset + k * period ∈ targets)).card ≤ targets.card := by
  apply Finset.card_le_card_of_injOn (fun k => offset + k * period)
  · intro k hk
    exact (Finset.mem_filter.mp hk).2
  · intro i _ j _ heq
    exact Nat.mul_right_cancel hperiod (Nat.add_left_cancel heq)

/-- The number of selected physical starts is bounded by the number of
marked occurrences, even if different marks have the same start. -/
theorem card_affine_positions_in_image_filter_le {α : Type*}
    (indices : Finset ℕ) (marks : Finset α) (start : α → ℕ)
    (offset period : ℕ) (hperiod : 0 < period) :
    (indices.filter (fun k => offset + k * period ∈ marks.image start)).card ≤ marks.card :=
  (card_affine_positions_filter_le indices (marks.image start) offset period hperiod).trans
    (Finset.card_image_le)

end ART
