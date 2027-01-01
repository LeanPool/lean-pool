/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCosetMasks
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Split the masks by size and count unordered pairs by their incidences. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Farthest
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {I : Type*} [Fintype I] {g : I → V} {F : Finset V}

open Classical in
/-- Outside a linear subspace, in the full ambient vector space. -/
def outside (U : Submodule (ZMod 2) V) : Finset V := univ.filter fun x => x ∉ U

open Classical in
theorem outside_mem {x : V} {U : Submodule (ZMod 2) V} :
    x ∈ outside U ↔ x ∉ U := mem_filter.trans (and_iff_right (mem_univ _))

theorem outside_card (U : Submodule (ZMod 2) V) :
    (outside U).card = Fintype.card V - 2 ^ Module.finrank (ZMod 2) U := by
  classical
  have size : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  unfold outside
  rw [← Fintype.card_subtype, Fintype.card_subtype_compl, ← size]

open Classical in
theorem sum_outside (U : Submodule (ZMod 2) V) (k : ℕ) :
    (∑ x : V, if x ∉ U then k else 0) = (outside U).card * k := by
  rw [← sum_filter, sum_const]
  simp [outside]

/-- Admissible masks consisting of one column. -/
def singles (g : I → V) := (masks g).filter fun F => F.card = 1

/-- Admissible masks consisting of two distinct columns. -/
def doubles (g : I → V) := (masks g).filter fun F => F.card = 2

open Classical in
/-- Columns forming an admissible two-element mask with x. -/
def partners (g : I → V) (x : V) := univ.filter fun y => ({x, y} : Finset V) ∈ doubles g

theorem singles_iff : F ∈ singles g ↔ F ∈ masks g ∧ F.card = 1 := mem_filter
theorem doubles_iff : F ∈ doubles g ↔ F ∈ masks g ∧ F.card = 2 := mem_filter

open Classical in
theorem partners_iff {x y : V} : y ∈ partners g x ↔ ({x, y} : Finset V) ∈ doubles g :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem mask_split (g : I → V) :
    (masks g).card = 1 + (singles g).card + (doubles g).card := by
  classical
  have eq : masks g = insert ∅ (singles g ∪ doubles g) := by
    ext F
    simp only [mem_insert, mem_union, singles_iff, doubles_iff]
    constructor
    · intro hf
      have m := mask_small hf
      by_cases h : F = ∅
      · exact Or.inl h
      have p := card_pos.mpr (ne_empty_iff_nonempty.mp h)
      rcases (show F.card = 1 ∨ F.card = 2 by omega) with one | two
      · exact Or.inr (Or.inl ⟨hf, one⟩)
      · exact Or.inr (Or.inr ⟨hf, two⟩)
    · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩)
      · exact empty_mask _
      · exact h
      · exact h
  have blank : (∅ : Finset V) ∉ singles g ∪ doubles g := by
    simp [singles_iff, doubles_iff]
  have dis : Disjoint (singles g) (doubles g) := by
    apply disjoint_left.mpr
    intro F hs hd
    have := (singles_iff.mp hs).2
    have := (doubles_iff.mp hd).2
    omega
  rw [eq, card_insert_of_notMem blank, card_union_of_disjoint dis]
  omega

theorem single_point_iff (few : (missing g).card < Module.finrank (ZMod 2) V) (x : V) :
    ({x} : Finset V) ∈ singles g ↔
      Module.finrank (ZMod 2) (flipHull (missing g)) + 1 = Module.finrank (ZMod 2) V ∧
      x ∉ flipHull (missing g) := by
  rw [← flip_span_one_rank few x, singles_iff, mem_masks]
  constructor
  · rintro ⟨⟨_, h | ⟨top, _⟩⟩, _⟩
    · exact ((singleton_nonempty x).ne_empty h).elim
    · exact top
  · intro top
    have out := ((flip_span_one_rank few x).mp top).2
    exact ⟨⟨singleton_subset_iff.mpr (flip_outside_column out),
      Or.inr ⟨top, Or.inl (card_singleton _)⟩⟩, card_singleton _⟩

theorem singles_card (few : (missing g).card < Module.finrank (ZMod 2) V) :
    (singles g).card = if Module.finrank (ZMod 2) (flipHull (missing g)) + 1 =
      Module.finrank (ZMod 2) V then (outside (flipHull (missing g))).card else 0 := by
  by_cases dim : Module.finrank (ZMod 2) (flipHull (missing g)) + 1 = Module.finrank (ZMod 2) V
  · rw [ite_eq_left dim]
    symm
    refine card_bij (fun x _ => ({x} : Finset V)) ?_ ?_ ?_
    · intro x hx
      exact (single_point_iff few x).mpr ⟨dim, outside_mem.mp hx⟩
    · intro x _ y _ e
      simpa using e
    · intro F hf
      obtain ⟨x, rfl⟩ := card_eq_one.mp (singles_iff.mp hf).2
      exact ⟨x, outside_mem.mpr ((single_point_iff few x).mp hf).2, rfl⟩
  · rw [ite_eq_right dim, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro F hf
    obtain ⟨x, rfl⟩ := card_eq_one.mp (singles_iff.mp hf).2
    exact dim ((single_point_iff few x).mp hf).1

open Classical in
theorem partner_test (g : I → V) (x y : V) :
    y ∈ partners g x ↔
      x ≠ y ∧ ({x, y} : Finset V) ⊆ univ.image g ∧
      flipHull (missing g ∪ {x, y}) = ⊤ ∧
      (∑ v ∈ missing g, v) ∈ flipHull {x, y} := by
  rw [partners_iff, doubles_iff, mem_masks]
  constructor
  · rintro ⟨⟨inc, empty | ⟨span, one | ⟨_, sum⟩⟩⟩, size⟩
    · rw [empty, card_empty] at size
      contradiction
    · omega
    · exact ⟨card_pair_eq_two_iff.mp size, inc, span, sum⟩
  · rintro ⟨ne, inc, span, sum⟩
    exact ⟨⟨inc, Or.inr ⟨span, Or.inr ⟨card_pair ne, sum⟩⟩⟩, card_pair ne⟩

open Classical in
/-- Match each partner with the pair containing the fixed point. -/
theorem partner_fiber (g : I → V) (x : V) :
    (partners g x).card = ((doubles g).filter fun F => x ∈ F).card := by
  refine card_bij (fun y _ => ({x, y} : Finset V)) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨partners_iff.mp hy, by simp⟩
  · intro y hy z _ e
    have ny := ((partner_test g x y).mp hy).1
    have mem : y ∈ ({x, z} : Finset V) := by rw [← e]; simp
    exact mem_singleton.mp ((mem_insert.mp mem).resolve_left ny.symm)
  · intro F hf
    obtain ⟨hp, hx⟩ := mem_filter.mp hf
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (doubles_iff.mp hp).2
    rcases mem_insert.mp hx with h | h
    · subst x
      exact ⟨v, partners_iff.mpr hp, rfl⟩
    · have he := mem_singleton.mp h
      subst x
      have swap : ({v, u} : Finset V) = {u, v} := by ext w; simp [or_comm]
      exact ⟨u, partners_iff.mpr (swap.symm ▸ hp), swap⟩

/-- Every unordered admissible pair contributes exactly two incidences. -/
theorem partner_sum (g : I → V) : (∑ x, (partners g x).card) = 2 * (doubles g).card := by
  classical
  calc
    _ = ∑ x, ∑ F ∈ doubles g, if x ∈ F then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [partner_fiber, sum_boole]
      simp
    _ = ∑ F ∈ doubles g, ∑ x, if x ∈ F then (1 : ℕ) else 0 := sum_comm
    _ = ∑ _F ∈ doubles g, (2 : ℕ) := by
      apply sum_congr rfl
      intro F hF
      have h : univ.filter (fun x => x ∈ F) = F := by ext u; simp
      rw [sum_boole, h, (doubles_iff.mp hF).2]
      simp
    _ = _ := by simp [mul_comm]

end
end ThreeWeight.General.IntegralWalsh.Farthest
