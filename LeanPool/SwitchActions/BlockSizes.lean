/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.LocalLinear

/-!
# Sizes of the switching subgroup and its quotient

The two strict size tests correspond to a discrepancy away from the prescribed direction and to
two distinct nonzero cosets.
-/

@[expose] public section

namespace DiscreteTheory.Motion
noncomputable section

variable {G C : Type*} [AddCommGroup G]

variable [Fintype G]

open scoped Classical in
/-- The finite set of points selected by the coset indicator. -/
def block (H : AddSubgroup G) (a : G) : Finset G :=
  Finset.univ.filter fun x => x + a ∈ H

open scoped Classical in
lemma in_block (H : AddSubgroup G) (a x : G) :
    x ∈ block H a ↔ x + a ∈ H := by simp [block]

open scoped Classical in
lemma size_zero (H : AddSubgroup G) : (block H 0).card = Fintype.card H := by
  rw [Fintype.card_subtype]
  simp [block]

variable (two : ∀ x : G, x + x = 0)
include two

open scoped Classical in
lemma double_size (H : AddSubgroup G) {a : G} (ha : a ∉ H) :
    (block H 0 ∪ block H a).card = 2 * Fintype.card H := by
  have ne : a ≠ 0 := fun e => ha (e.symm ▸ H.zero_mem)
  have eq : block H a = moved (flip a (onBlock H a)) := by
    ext z
    simp only [in_block, move_flip ne, onBlock, decide_eq_true_eq]
  have disj : Disjoint (block H 0) (block H a) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have m : x ∈ H := by simpa only [in_block, add_zero] using hx
    have n := H.add_mem m ((in_block H a x).mp hy)
    rw [← add_assoc, two, zero_add] at n
    exact ha n
  rw [Finset.card_union_of_disjoint disj, size_zero, eq, block_card two H ne, two_mul]

open scoped Classical in
lemma outside_pair (H : AddSubgroup G) :
    2 * Fintype.card H < Fintype.card G ↔
    ∃ x y, x ∉ H ∧ y ∉ H ∧ x + y ∉ H := by
  constructor
  · intro big
    obtain ⟨x, _, ax⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := block H 0) (t := Finset.univ) (by
        rw [size_zero, Finset.card_univ]; omega)
    have hx : x ∉ H := by simpa only [in_block, add_zero] using ax
    obtain ⟨y, _, ay⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := block H 0 ∪ block H x) (t := Finset.univ) (by
        rw [double_size two H hx, Finset.card_univ]; exact big)
    refine ⟨x, y, hx, ?_⟩
    simpa only [Finset.mem_union, in_block, add_zero, add_comm y x, not_or] using ay
  · rintro ⟨x, y, hx, hy, hxy⟩
    rw [← double_size two H hx, ← Finset.card_univ]
    refine Finset.card_lt_card ⟨Finset.subset_univ _, fun h => ?_⟩
    have e := h (Finset.mem_univ y)
    simp only [Finset.mem_union, in_block, add_zero, add_comm y x] at e
    exact e.elim hy hxy

open scoped Classical in
omit two in
lemma big_block (H : AddSubgroup G) {u h : G} (hu : u ∈ H) (hh : h ∈ H)
    (ne : u ≠ 0) (nz : h ≠ 0) (diff : h ≠ u) : 2 < Fintype.card H := by
  let L : Finset G := {u, 0}
  have sub : L ⊂ block H 0 := by
    constructor
    · intro x hv
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [in_block, hu]
    · intro r
      have a := r (show h ∈ block H 0 by simp [in_block, hh])
      simp [L, diff, nz] at a
  have eq : L.card = 2 := by simp [L, ne]
  rw [← eq, ← size_zero]
  exact Finset.card_lt_card sub

open scoped Classical in
lemma spot (A : G → C) (u : G) (large : 2 < Fintype.card (spanAt A u)) :
    ∃ h, h ∈ spanAt A u ∧ h ≠ 0 ∧ h ≠ u ∧ A (h + u) ≠ A h := by
  by_contra empty
  let K := grow two (⊥ : AddSubgroup G) u
  have only (x : G) : x ∈ K ↔ x = 0 ∨ x = u := by
    change x ∈ (⊥ : AddSubgroup G) ∨ x + u ∈ (⊥ : AddSubgroup G) ↔ _
    simp only [AddSubgroup.mem_bot, cancel_two two]
  have inc : spanAt A u ≤ K := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    apply (only x).mpr
    rcases hx with e | d
    · exact Or.inr e
    by_contra bad
    have a := not_or.mp bad
    exact empty ⟨x, AddSubgroup.subset_closure (Or.inr d), a.1, a.2, d⟩
  have sub : block (spanAt A u) 0 ⊆ ({0, u} : Finset G) := by
    intro x hx
    simp only [in_block, add_zero] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (only x).mp (inc hx)
  have le := (Finset.card_le_card sub).trans (Finset.card_insert_le 0 {u})
  rw [size_zero, Finset.card_singleton] at le
  omega

end
end DiscreteTheory.Motion
