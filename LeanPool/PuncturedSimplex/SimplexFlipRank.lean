/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFlipGeometry

/-! Rank alternatives for one or two translated flips in a binary simplex code. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Span of a finite set of column vectors. -/
abbrev flipHull (S : Finset V) := Submodule.span (ZMod 2) (↑S : Set V)

open Classical in
private theorem flip_insert_same (S : Finset V) (x : V) (mem : x ∈ flipHull S) :
    flipHull (insert x S) = flipHull S := by
  unfold flipHull
  rw [coe_insert, Submodule.span_insert_eq_span mem]

open Classical in
private theorem flip_insert_mem (S : Finset V) (x y : V) :
    x ∈ flipHull (insert y S) ↔ x ∈ flipHull S ∨ x + y ∈ flipHull S := by
  unfold flipHull
  rw [coe_insert, Submodule.mem_span_insert']
  constructor
  · rintro ⟨c, h⟩
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with e | e
    · left
      simpa [e] using h
    · right
      simpa [e] using h
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩

open Classical in
theorem flip_pair_mem (x y s : V) :
    s ∈ flipHull {x, y} ↔ s = 0 ∨ s = x ∨ s = y ∨ s = x + y := by
  unfold flipHull
  rw [coe_insert, coe_singleton, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    have binary : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases binary a with e | e <;> rcases binary b with f | f <;> simp [e, f]
  · rintro (e | e | e | e)
    · exact ⟨0, 0, by simp [e]⟩
    · exact ⟨1, 0, by simp [e]⟩
    · exact ⟨0, 1, by simp [e]⟩
    · exact ⟨1, 1, by simp [e]⟩

variable [Fintype V] {T : Finset V}

omit [Fintype V] in
open Classical in
private theorem flip_insert_rank [Finite V] (S : Finset V) (x : V) :
    Module.finrank (ZMod 2) (flipHull (insert x S)) =
      Module.finrank (ZMod 2) (flipHull S) + if x ∈ flipHull S then 0 else 1 := by
  by_cases h : x ∈ flipHull S
  · rw [ite_eq_left h, add_zero, flip_insert_same S x h]
  · rw [ite_eq_right h]
    unfold flipHull
    rw [coe_insert, Submodule.span_insert, sup_comm, Submodule.finrank_sup_span_singleton h]

omit [Fintype V] in
open Classical in
theorem flip_span_one_rank [Finite V] (small : T.card < Module.finrank (ZMod 2) V) (x : V) :
    flipHull (T ∪ {x}) = ⊤ ↔
      Module.finrank (ZMod 2) (flipHull T) + 1 = Module.finrank (ZMod 2) V ∧
      x ∉ flipHull T := by
  have low : Module.finrank (ZMod 2) (flipHull T) < Module.finrank (ZMod 2) V :=
    (finrank_span_finset_le_card T).trans_lt small
  rw [union_comm, singleton_union, Submodule.eq_top_iff_finrank_eq, flip_insert_rank]
  by_cases h : x ∈ flipHull T
  · rw [ite_eq_left h, add_zero]
    exact iff_of_false low.ne (fun q => q.2 h)
  · simp [h]

omit [Fintype V] in
open Classical in
/-- A pair spans over the punctures in codimension one or two only. -/
theorem flip_span_pair_rank [Finite V] (small : T.card < Module.finrank (ZMod 2) V) (x y : V) :
    flipHull (T ∪ {x, y}) = ⊤ ↔
      (Module.finrank (ZMod 2) (flipHull T) + 1 = Module.finrank (ZMod 2) V ∧
        (x ∉ flipHull T ∨ y ∉ flipHull T)) ∨
      (Module.finrank (ZMod 2) (flipHull T) + 2 = Module.finrank (ZMod 2) V ∧
        x ∉ flipHull T ∧ y ∉ flipHull T ∧ x + y ∉ flipHull T) := by
  have low : Module.finrank (ZMod 2) (flipHull T) < Module.finrank (ZMod 2) V :=
    (finrank_span_finset_le_card T).trans_lt small
  have e : T ∪ {x, y} = insert x (insert y T) := by
    ext v
    simp
  rw [e, Submodule.eq_top_iff_finrank_eq, flip_insert_rank]
  by_cases hy : y ∈ flipHull T
  · rw [flip_insert_same _ _ hy]
    by_cases hx : x ∈ flipHull T
    · simp [hy, hx, low.ne]
    · simp [hy, hx]
  · have bound := (flipHull (insert x (insert y T))).finrank_le
    rw [flip_insert_rank, flip_insert_rank] at bound
    rw [flip_insert_rank]
    by_cases hx : x ∈ flipHull T
    · simp [hy, hx, flip_insert_mem]
    · by_cases hxy : x + y ∈ flipHull T
      · simp [hy, hx, hxy, flip_insert_mem]
      · simp [hy, hx, hxy, flip_insert_mem] at bound ⊢
        omega

omit [Fintype V] in
theorem flip_sum_ne_zero (small : T.card < Module.finrank (ZMod 2) V)
    (rank : 2 ≤ Module.finrank (ZMod 2) V)
    (hyp : Module.finrank (ZMod 2) (flipHull T) + 1 = Module.finrank (ZMod 2) V) :
    (∑ x ∈ T, x) ≠ 0 := by
  classical
  intro h
  have bound : Module.finrank (ZMod 2) (flipHull T) ≤ T.card := finrank_span_finset_le_card T
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
  rw [← sum_erase_add T _ hx] at h
  have eq : (∑ y ∈ T.erase x, y) = x := by
    calc
      _ = (∑ y ∈ T.erase x, y) + x + x := by rw [add_assoc, add_own, add_zero]
      _ = _ := by rw [h, zero_add]
  have mem : (∑ y ∈ T.erase x, y) ∈ flipHull (T.erase x) :=
    Submodule.sum_mem _ fun _ hy => Submodule.subset_span hy
  rw [eq] at mem
  have same := flip_insert_same _ _ mem
  rw [insert_erase hx] at same
  have low : Module.finrank (ZMod 2) (flipHull (T.erase x)) ≤ (T.erase x).card :=
    finrank_span_finset_le_card _
  rw [← same, card_erase_of_mem hx] at low
  omega

variable {I : Type*} [Fintype I] {g : I → V} {y : I → ZMod 2}
variable {a : Form V} {q : ℕ}

open Classical in
theorem flip_one_rank_iff (pg : projective g)
    (len : (missing g).card + 1 + 2 * q = Fintype.card I)
    (fewT : (missing g).card < Module.finrank (ZMod 2) V)
    {u : V} (hu : u ∈ univ.image g)
    (flip : ∀ i, y i = a (g i) ↔ g i = u) :
    reaches g q y ↔
      Module.finrank (ZMod 2) (flipHull (missing g)) + 1 = Module.finrank (ZMod 2) V ∧
        u ∉ flipHull (missing g) := by
  have inc : ({u} : Finset V) ⊆ univ.image g := singleton_subset_iff.mpr hu
  exact (flip_one_span_iff pg len inc (card_singleton _) (by simpa using flip)).trans
    (flip_span_one_rank fewT u)

open Classical in
/-- In codimension one the puncture sum is a nonzero sum of members of
the flipped pair. In codimension two the sum is zero and the two quotient
classes are linearly independent. -/
theorem flip_two_rank_iff (pg : projective g)
    (len : (missing g).card + 1 + 2 * q = Fintype.card I)
    (fewT : (missing g).card < Module.finrank (ZMod 2) V)
    (rank : 2 ≤ Module.finrank (ZMod 2) V)
    {u v : V} (ne : u ≠ v) (inc : ({u, v} : Finset V) ⊆ univ.image g)
    (flip : ∀ i, y i = a (g i) ↔ g i ∈ ({u, v} : Finset V)) :
    reaches g q y ↔
      let U := flipHull (missing g)
      let s := ∑ x ∈ missing g, x
      (Module.finrank (ZMod 2) U + 1 = Module.finrank (ZMod 2) V ∧
        (u ∉ U ∨ v ∉ U) ∧ (s = u ∨ s = v ∨ s = u + v)) ∨
      (Module.finrank (ZMod 2) U + 2 = Module.finrank (ZMod 2) V ∧
        u ∉ U ∧ v ∉ U ∧ u + v ∉ U ∧ s = 0) := by
  rw [flip_two_span_iff pg len fewT inc (card_pair ne) flip]
  let U := flipHull (missing g)
  let s := ∑ x ∈ missing g, x
  have inside : s ∈ U := Submodule.sum_mem _ fun _ hx => Submodule.subset_span hx
  change flipHull (missing g ∪ {u, v}) = ⊤ ∧ s ∈ flipHull {u, v} ↔ _
  rw [flip_span_pair_rank fewT, flip_pair_mem]
  constructor
  · rintro ⟨case1 | case2, sum⟩
    · have nz : s ≠ 0 := flip_sum_ne_zero fewT rank case1.1
      exact Or.inl ⟨case1.1, case1.2, sum.resolve_left nz⟩
    · obtain ⟨dim, hu, hv, hd⟩ := case2
      refine Or.inr ⟨dim, hu, hv, hd, ?_⟩
      rcases sum with z | x | y' | d
      · exact z
      · exact (hu (x ▸ inside)).elim
      · exact (hv (y' ▸ inside)).elim
      · exact (hd (d ▸ inside)).elim
  · rintro (⟨dim, out, sum⟩ | ⟨dim, hu, hv, hd, z⟩)
    · exact ⟨Or.inl ⟨dim, out⟩, Or.inr sum⟩
    · exact ⟨Or.inr ⟨dim, hu, hv, hd⟩, Or.inl z⟩

end
end ThreeWeight.General.IntegralWalsh
