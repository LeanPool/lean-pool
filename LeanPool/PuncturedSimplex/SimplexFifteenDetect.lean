/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFlipRank
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A collision of short translated sums compresses their union by one column. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Fifteen
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {A B S F : Finset V} {a b x : V} {h : ℕ}

open Classical in
omit [Fintype V] in
private theorem pivot (hx : x ∈ A) (outside : x ∉ B)
    (ha : a ∈ flipHull S) (hb : b ∈ flipHull S)
    (eq : (∑ v ∈ A, v) + a = (∑ v ∈ B, v) + b) :
    x ∈ flipHull ((A ∪ B).erase x ∪ S) := by
  let L := flipHull ((A ∪ B).erase x ∪ S)
  have inc : flipHull S ≤ L := by
    apply Submodule.span_le.mpr
    intro v hv
    exact Submodule.subset_span (mem_union_right _ hv)
  have left : (∑ v ∈ A.erase x, v) ∈ L := by
    apply Submodule.sum_mem
    intro y hy
    obtain ⟨ne, mem⟩ := mem_erase.mp hy
    exact Submodule.subset_span (mem_union_left _ (mem_erase.mpr ⟨ne, mem_union_left _ mem⟩))
  have right : (∑ v ∈ B, v) ∈ L := by
    apply Submodule.sum_mem
    intro y hy
    have ne : y ≠ x := fun h => outside (h ▸ hy)
    exact Submodule.subset_span (mem_union_left _ (mem_erase.mpr ⟨ne, mem_union_right _ hy⟩))
  have e : x = ((∑ v ∈ B, v) + b) - ((∑ v ∈ A.erase x, v) + a) := by
    rw [eq_sub_iff_add_eq, ← eq, ← sum_erase_add A (fun v => v) hx, ← add_assoc, add_comm x]
  change x ∈ L
  rw [e]
  exact L.sub_mem (L.add_mem right (inc hb)) (L.add_mem left (inc ha))

open Classical in
/-- Pigeonhole, allowing offsets from a previously spanned set.
The selected pivot is in the new columns and can be recovered from
the other new columns and the previous spanning set. -/
theorem collision {choices : Finset (Finset V)} {offsets : Finset V}
    (allowed : ∀ A ∈ choices, A ⊆ F ∧ A.card ≤ h)
    (inside : ∀ a ∈ offsets, a ∈ flipHull S)
    (many : Fintype.card V < choices.card * offsets.card) :
    ∃ Y ⊆ F, Y.card ≤ 2 * h ∧ ∃ x ∈ Y, x ∈ flipHull (Y.erase x ∪ S) := by
  let f : Finset V × V → V := fun p => (∑ v ∈ p.1, v) + p.2
  rw [← card_product, ← card_univ] at many
  obtain ⟨⟨A, a⟩, pa, ⟨B, b⟩, pb, ne, eq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to many
      (show Set.MapsTo f _ _ from fun _ _ => mem_univ _)
  change (∑ v ∈ A, v) + a = (∑ v ∈ B, v) + b at eq
  have distinct : A ≠ B := by
    intro e
    subst B
    exact ne (Prod.ext rfl (add_left_cancel eq))
  obtain ⟨ma, oa⟩ := mem_product.mp pa
  obtain ⟨mb, ob⟩ := mem_product.mp pb
  obtain ⟨sa, la⟩ := allowed A ma
  obtain ⟨sb, lb⟩ := allowed B mb
  refine ⟨A ∪ B, union_subset sa sb, (card_union_le A B).trans (by omega), ?_⟩
  by_cases sub : A ⊆ B
  · obtain ⟨x, hx, absent⟩ :=
      not_subset.mp (show ¬ B ⊆ A from fun p => distinct (Subset.antisymm sub p))
    rw [union_comm]
    exact ⟨x, mem_union_left _ hx, pivot hx absent (inside _ ob) (inside _ oa) eq.symm⟩
  · obtain ⟨x, hx, absent⟩ := not_subset.mp sub
    exact ⟨x, mem_union_left _ hx, pivot hx absent (inside _ oa) (inside _ ob) eq⟩

end
end ThreeWeight.General.IntegralWalsh.Fifteen
