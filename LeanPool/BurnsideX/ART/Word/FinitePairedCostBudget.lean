/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith

/-! # Finite accounting for actual paired cuts -/

@[expose] public section

namespace ART

/-- Proof data for a finite cut accounting. The credit, birth and loss
functions are candidate data; no matching or geometric bound is constructed. -/
structure FinitePairedCostBudgetHypotheses {α β : Type*}
    (C : Finset α) (D : Finset β) (costC : α → ℚ) (costD : β → ℚ)
    (credit : α → β → ℚ) (birth : α → ℚ) (loss : β → ℚ)
    (removed born : ℚ) : Prop where
  rows : ∀ p ∈ C, costC p ≤ (∑ q ∈ D, credit p q) + birth p
  columns : ∀ q ∈ D, (∑ p ∈ C, credit p q) + loss q ≤ costD q
  removed : removed ≤ ∑ q ∈ D, loss q
  born : (∑ p ∈ C, birth p) ≤ born

/-- Sum the same credits once on each side. Growth, merging and new
occurrences must already be accounted for in the supplied rows and columns. -/
theorem FinitePairedCostBudgetHypotheses.cost_le {α β : Type*}
    {C : Finset α} {D : Finset β} {costC : α → ℚ} {costD : β → ℚ}
    {credit : α → β → ℚ} {birth : α → ℚ} {loss : β → ℚ} {removed born : ℚ}
    (h : FinitePairedCostBudgetHypotheses C D costC costD credit birth loss removed born) :
    (∑ p ∈ C, costC p) + (removed - born) ≤ ∑ q ∈ D, costD q := by
  have hrows := Finset.sum_le_sum h.rows
  have hcolumns := Finset.sum_le_sum h.columns
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hrows
  rw [Finset.sum_add_distrib] at hcolumns
  linarith only [hrows, hcolumns, h.removed, h.born]

end ART
