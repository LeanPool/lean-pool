/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Lean.Elab.Tactic.Omega

/-! # Count consecutive surviving indices from explicit endpoint losses -/

@[expose] public section

namespace ART

/-- A common budget for cropping and the two endpoint losses gives the
required number of actual indices. No periodic geometry is assumed here. -/
theorem range_filter_card_lower_bound_of_endpoint_losses
    (N M total left right : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hbudget : N + left + right ≤ M + total)
    (hinside : ∀ k, left ≤ k → k + right < M → P k) :
    N - total ≤ ((Finset.range M).filter P).card := by
  by_cases hsmall : N ≤ total
  · rw [Nat.sub_eq_zero_of_le hsmall]
    exact Nat.zero_le _
  have hinj : Function.Injective (fun k : ℕ => k + left) :=
    fun _ _ h => Nat.add_right_cancel h
  have hsubset : (Finset.range (M - left - right)).image (fun k => k + left) ⊆
      (Finset.range M).filter P := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hjM := Finset.mem_range.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact hinside (j + left) (by omega) (by omega)
  have hcard : M - left - right ≤ ((Finset.range M).filter P).card := by
    simpa only [Finset.card_image_of_injective _ hinj, Finset.card_range] using
      Finset.card_le_card hsubset
  exact (by omega : N - total ≤ M - left - right).trans hcard

end ART
