/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Order.Cover
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic

/-! # A linear order's consecutive-label graph has degree at most two -/

@[expose] public section

namespace ART

/-- Mathlib's cover relation supplies the consecutive-label graph without
a new graph definition. It is symmetric, irreflexive, has no skipped labels,
and has degree at most two on every finite subset. -/
theorem linear_order_cover_graph_bounds {ι : Type*} [LinearOrder ι]
    (E : ι → ι → Prop) [DecidableRel E]
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i) (S : Finset ι) :
    (∀ i j, E i j → E j i) ∧ (∀ i, ¬E i i) ∧
      (∀ i j, E i j → ∀ k, i < k → k < j → False) ∧
      (∀ j, (S.filter (E j)).card ≤ 2) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hE j i).mpr ((hE i j).mp hij).symm
  · intro i hii
    rcases (hE i i).mp hii with h | h <;> exact covBy_irrefl h
  · intro i j hij k hik hkj
    rcases (hE i j).mp hij with h | h
    · exact not_covBy_of_lt_of_lt hik hkj h
    · exact lt_asymm (lt_trans hik hkj) h.lt
  · intro j
    have hleft : (S.filter (fun i => i ⋖ j)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact (Finset.mem_filter.mp ha).2.unique_left (Finset.mem_filter.mp hb).2
    have hright : (S.filter (fun i => j ⋖ i)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact (Finset.mem_filter.mp ha).2.unique_right (Finset.mem_filter.mp hb).2
    have hsplit : S.filter (E j) =
        S.filter (fun i => i ⋖ j) ∪ S.filter (fun i => j ⋖ i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, hE]
      exact ⟨fun ⟨hi, h⟩ => h.elim (fun h => Or.inr ⟨hi, h⟩) (fun h => Or.inl ⟨hi, h⟩),
        fun h => h.elim (fun ⟨hi, h⟩ => ⟨hi, Or.inr h⟩) (fun ⟨hi, h⟩ => ⟨hi, Or.inl h⟩)⟩
    rw [hsplit]
    exact (Finset.card_union_le _ _).trans (by omega)

end ART
