/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFifteenDetect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Rank savings from successive short sums and extension by arbitrary columns. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Fifteen
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

variable {S Y A : Finset V} {x : V} {u : ℕ}

/-- The columns of S can be spanned using at least u fewer vectors. -/
def saving (S : Finset V) (u : ℕ) : Prop :=
  ∃ G : Finset V, G.card + u ≤ S.card ∧ ∀ x ∈ S, x ∈ flipHull G

theorem trivial_saving (S : Finset V) : saving S 0 :=
  ⟨S, le_rfl, fun _ hx => Submodule.subset_span hx⟩

open Classical in
theorem add_pivot (old : saving S u) (fresh : Disjoint Y S)
    (hx : x ∈ Y) (mem : x ∈ flipHull (Y.erase x ∪ S)) :
    saving (Y ∪ S) (u + 1) := by
  obtain ⟨G, w, sp⟩ := old
  let L := flipHull (Y.erase x ∪ G)
  have inc : flipHull G ≤ L := by
    apply Submodule.span_le.mpr
    intro v hv
    exact Submodule.subset_span (mem_union_right _ hv)
  have extra : ∀ v ∈ Y.erase x, v ∈ L := fun _ hv =>
    Submodule.subset_span (mem_union_left _ hv)
  have large : flipHull (Y.erase x ∪ S) ≤ L := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact extra _ h
    · exact inc (sp _ h)
  refine ⟨Y.erase x ∪ G, ?_, ?_⟩
  · rw [card_union_of_disjoint fresh]
    have b := card_union_le (Y.erase x) G
    rw [card_erase_of_mem hx] at b
    have : 0 < Y.card := card_pos.mpr ⟨x, hx⟩
    omega
  · intro v hv
    rcases mem_union.mp hv with h | h
    · by_cases e : v = x
      · rw [e]
        exact large mem
      · exact extra _ (mem_erase.mpr ⟨e, h⟩)
    · exact inc (sp _ h)

/-- Adding any further columns preserves a lower bound for the saving. -/
theorem extend_saving (old : saving S u) (sub : S ⊆ A) : saving A u := by
  classical
  obtain ⟨G, w, sp⟩ := old
  have inc : flipHull G ≤ flipHull (G ∪ (A \ S)) := by
    apply Submodule.span_le.mpr
    intro v hv
    exact Submodule.subset_span (mem_union_left _ hv)
  refine ⟨G ∪ (A \ S), ?_, ?_⟩
  · have b := card_union_le G (A \ S)
    rw [card_sdiff_of_subset sub] at b
    have := card_le_card sub
    omega
  · intro v hv
    by_cases h : v ∈ S
    · exact inc (sp _ h)
    · exact Submodule.subset_span (mem_union_right _ (mem_sdiff.mpr ⟨hv, h⟩))

end
end ThreeWeight.General.IntegralWalsh.Fifteen
