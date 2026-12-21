/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Starts

/-! # Deleting a labelled exceptional set in both directions -/

@[expose] public section

namespace Chowla.Lift

open Finset Chowla.Paths Chowla.Clusters
noncomputable section

variable {α : Type*} [DecidableEq α] {E : Edges α} {D : Finset (Arc α)}
  {p q : ℕ} {x y : α}

/-- Reverse an arc and exchange its two edge labels. -/
def flip (e : Arc α) : Arc α := (e.2.1, e.1, e.2.2.2, e.2.2.1)

/-- Symmetric deletion, retaining exactly the pairs which pass both tests. -/
def remove (E : Edges α) (D : Finset (Arc α)) : Edges α :=
  fun x y => (E x y).filter fun pq => (x, y, pq) ∉ D ∧ (y, x, pq.2, pq.1) ∉ D

@[simp] theorem mem_remove :
    (p, q) ∈ remove E D x y ↔ (p, q) ∈ E x y ∧ (x, y, p, q) ∉ D ∧ (y, x, q, p) ∉ D :=
  mem_filter

theorem remove_le (E : Edges α) (D : Finset (Arc α)) : remove E D ≤ E :=
  fun _ _ => filter_subset _ _

theorem Balanced.remove (h : Balanced E) (D : Finset (Arc α)) : Balanced (remove E D) := by
  intro x y p q hp
  obtain ⟨hh, h1, h2⟩ := mem_remove.mp hp
  exact mem_remove.mpr ⟨h hh, h2, h1⟩

variable [Fintype α]

/-- All directed labelled edges of the finite graph. -/
def arcs (E : Edges α) : Finset (Arc α) :=
  univ.biUnion (fun x => (row E univ x).image (Prod.mk x))

@[simp] theorem mem_arcs : (x, y, p, q) ∈ arcs E ↔ (p, q) ∈ E x y := by
  simp [arcs]

theorem card_arcs (E : Edges α) : ((arcs E).card : ℝ) = countEdges E univ univ := by
  rw [arcs, card_biUnion, count_rows, Nat.cast_sum]
  · exact sum_congr rfl fun _ _ =>
      congrArg Nat.cast (card_image_of_injective _ (Prod.mk_right_injective _))
  intro i _ j _ hij
  refine disjoint_left.mpr ?_
  intro z hi hj
  obtain ⟨u, _, rfl⟩ := mem_image.mp hi
  obtain ⟨v, _, he⟩ := mem_image.mp hj
  exact hij (congrArg Prod.fst he.symm)

theorem remove_cost (E : Edges α) (D : Finset (Arc α)) :
    countEdges E univ univ - countEdges (remove E D) univ univ ≤ 2 * (D.card : ℝ) := by
  have hsub : arcs E ⊆ arcs (remove E D) ∪ (D ∪ D.image flip) := by
    rintro ⟨x, y, p, q⟩ hp
    by_cases h : (x, y, p, q) ∈ D
    · exact mem_union_right _ (mem_union_left _ h)
    by_cases h' : (y, x, q, p) ∈ D
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem flip h'))
    exact mem_union_left _ (mem_arcs.mpr (mem_remove.mpr ⟨mem_arcs.mp hp, h, h'⟩))
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))))
  rw [← card_arcs, ← card_arcs, sub_le_iff_le_add', two_mul]
  exact_mod_cast hle

theorem remove_edges {Y : ℝ} {P : Finset ℕ} (hY : 0 < Y) (hP : 0 < P.card)
    (E : Edges α) (D : Finset (Arc α)) :
    edges (1 / Y) (kernel Y P E) univ univ -
      edges (1 / Y) (kernel Y P (remove E D)) univ univ ≤
        2 * (D.card : ℝ) / (Y * (P.card : ℝ) ^ 2) := by
  rw [kernel_edges hY, kernel_edges hY, ← sub_div]
  exact div_le_div_of_nonneg_right (remove_cost E D) (by positivity)

end
end Chowla.Lift
