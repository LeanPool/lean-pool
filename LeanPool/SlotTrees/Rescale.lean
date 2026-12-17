/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Finite
public import LeanPool.SlotTrees.Shift
public import Mathlib.Analysis.Real.Sqrt

/-!
# Rescaling the finite witnesses

The shift of weights and capacity in `Bins.shift` preserves the exact
packing optimum and both configuration LP optima.
-/

@[expose] public section

namespace SlotTree
open Bins
noncomputable section

open scoped Classical in
/-- The observation following Theorem 1 holds for every witness, including
the exact numerical examples, with no change to the gap. -/
theorem Realizes.near_third {n b : ℕ} (h : Realizes n b) {ε : ℝ} (pos : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (C : ℕ) (w : I → ℕ),
      Fintype.card I = n ∧ 0 < C ∧ TwoThree C w ∧ Function.Injective w ∧
      (∀ i, |(w i : ℝ) / C - 1 / 3| < ε) ∧ IsLeast {d | Packs C w d} b ∧
      ∀ M : Model, IsLeast (Costs M C w) ((n : ℝ) / 3) := by
  obtain ⟨I, hI, C, w, card, hC, range, inj, opt, cost⟩ := h
  obtain ⟨D, range', close⟩ := shift_close hC range pos
  refine ⟨I, hI, C + 3 * D, fun i => w i + D, card, by omega, range', ?_, close, ?_, ?_⟩
  · exact fun i j he => inj (Nat.add_right_cancel he)
  · simpa only [shift_packs range] using opt
  · intro M
    rw [shift_costs range]
    exact cost M

end
end SlotTree
