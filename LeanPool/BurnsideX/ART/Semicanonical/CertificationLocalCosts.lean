/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Order.Cover
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-! # Replacing actual neighbour masks by three Boolean side choices -/

@[expose] public section

namespace ART

/-- Data local to the immediate neighbours of a fixed label admit a
three-Boolean table, in the order left side, own side, right side. A missing
boundary neighbour makes its corresponding Boolean irrelevant. The table
is constructed from actual finite masks rather than supplied as an assumption. -/
theorem exists_cover_neighbour_cost_table {ι α : Type*} [LinearOrder ι] [Fintype ι]
    (j : ι) (E : ι → ι → Prop) [DecidableRel E]
    (hE : ∀ i k, E i k ↔ i ⋖ k ∨ k ⋖ i)
    (f : Bool → Finset ι → α)
    (hlocal : ∀ own T, T ⊆ Finset.univ.erase j → f own T = f own (T.filter (E j))) :
    ∃ cost : Bool → Bool → Bool → α,
      (∀ own T l r, T ⊆ Finset.univ.erase j →
        (∀ i, i ⋖ j → (i ∈ T ↔ l = true)) →
        (∀ i, j ⋖ i → (i ∈ T ↔ r = true)) → f own T = cost l own r) ∧
      ((∀ i, ¬i ⋖ j) → ∀ own r, cost false own r = cost true own r) ∧
      ((∀ i, ¬j ⋖ i) → ∀ l own, cost l own false = cost l own true) := by
  classical
  let mask := fun l r : Bool => Finset.univ.filter
    (fun i => (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ r = true))
  let cost := fun l own r : Bool => f own (mask l r)
  refine ⟨cost, ?_, ?_, ?_⟩
  · intro own T l r hT hleft hright
    have hfilter : T.filter (E j) = mask l r := by
      ext i
      simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hi, he⟩
        rcases (hE j i).mp he with hji | hij
        · exact Or.inr ⟨hji, (hright i hji).mp hi⟩
        · exact Or.inl ⟨hij, (hleft i hij).mp hi⟩
      · intro hi
        rcases hi with ⟨hij, hl⟩ | ⟨hji, hr⟩
        · exact ⟨(hleft i hij).mpr hl, (hE j i).mpr (Or.inr hij)⟩
        · exact ⟨(hright i hji).mpr hr, (hE j i).mpr (Or.inl hji)⟩
    exact (hlocal own T hT).trans (congrArg (f own) hfilter)
  · intro hnone own r
    change f own (mask false r) = f own (mask true r)
    congr 1
    ext i
    simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and,
      hnone i, false_and, false_or]
  · intro hnone l own
    change f own (mask l false) = f own (mask l true)
    congr 1
    ext i
    simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and,
      hnone i, false_and, or_false]

end ART
