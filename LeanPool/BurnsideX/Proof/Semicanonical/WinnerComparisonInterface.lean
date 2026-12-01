/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRun

/-! # Conditional comparison-policy laws for the actual winner estimate -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The conditional winner-mask estimate can use comparison policies enlarged
only after their minima comparison law is proved. This supplies no new run or
tie choice, and never substitutes its scalar rows for the actual physical frame. -/
structure RankWinnerComparisonPolicyHypotheses (N : ℕ)
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (minimum : Fin N → Bool → Bool × Bool)
    (allowedLeft allowedRight : Fin N → Bool → Prop) : Prop where
  left : ∀ j i, i ⋖ j → ∀ own,
    (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedLeft j own
  right : ∀ j i, j ⋖ i → ∀ own,
    (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedRight j own
  left_boundary : ∀ j, (∀ i, ¬i ⋖ j) → ∀ own, allowedLeft j own
  right_boundary : ∀ j, (∀ i, ¬j ⋖ i) → ∀ own, allowedRight j own
  minimum_le : ∀ j own (p : Bool × Bool), allowedLeft j p.1 ∧ allowedRight j p.2 →
    cost j (minimum j own).1 own (minimum j own).2 ≤ cost j p.1 own p.2

end BurnsideX.Proof
