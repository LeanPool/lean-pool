/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

/-! # Cubic Shape Connectivity -/

@[expose] public section
namespace U1.Chi.Descent
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Displacements accessible using at most n edges from a prescribed finite menu. -/
def walkMenu (D : Finset G) : ℕ → Finset G
  | 0 => {0}
  | n + 1 => (walkMenu D n).biUnion fun a => (insert 0 D).image fun d => d + a

theorem walkMenu_stay (D : Finset G) (n : ℕ) : walkMenu D n ⊆ walkMenu D (n + 1) :=
  by
  intro a ha
  exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨0, mem_insert_self _ _, zero_add _⟩⟩

theorem walkMenu_step {D : Finset G} {n : ℕ} {d a : G} (hd : d ∈ D) (ha : a ∈ walkMenu D n) :
    d + a ∈ walkMenu D (n + 1) :=
  mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨d, mem_insert_of_mem hd, rfl⟩⟩

theorem walkMenu_card (D : Finset G) (n : ℕ) : (walkMenu D n).card ≤ (D.card + 1) ^ n := by
  induction n with
  | zero => simp [walkMenu]
  | succ n ih =>
    calc
      _ ≤ ∑ a ∈ walkMenu D n, ((insert 0 D).image fun d => d + a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ walkMenu D n, (D.card + 1) := by
        exact sum_le_sum (fun _ _ => card_image_le.trans (card_insert_le _ _))
      _ ≤ _ := by simpa [pow_succ] using Nat.mul_le_mul_right (D.card + 1) ih

/-- If a directed edge with an allowed displacement crosses every proper
nonempty cut, all anchored differences are sums of at most k allowed displacements.
No spanning tree, orientation, or independence witness is assumed as input. -/
theorem offsets_of_cuts {I : Type*} [Fintype I] (p : I → G) (a : I) (D : Finset G)
    (cut : ∀ t ⊂ (univ : Finset I), t.Nonempty → ∃ i ∈ t, ∃ j ∉ t, p j - p i ∈ D) :
    ∀ j, p j - p a ∈ walkMenu D (Fintype.card I) := by
  classical
  let A (n : ℕ) := (univ : Finset I).filter (fun j => p j - p a ∈ walkMenu D n)
  have grow (n : ℕ) : A n ⊆ A (n + 1) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, walkMenu_stay _ _ (mem_filter.mp hi).2⟩
  have memA (n : ℕ) : a ∈ A n := by
    induction n with
    | zero => simp [A, walkMenu]
    | succ n ih => exact grow n ih
  have prog (n : ℕ) : A n = univ ∨ n + 1 ≤ (A n).card := by
    induction n with
    | zero => exact Or.inr (card_pos.mpr ⟨_, memA _⟩)
    | succ n ih =>
      by_cases done' : A (n + 1) = univ
      · exact Or.inl done'
      · have notfull : A n ≠ univ := fun h =>
          done' (eq_univ_of_forall (fun i => grow n (h ▸ mem_univ i)))
        have prop : A n ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, notfull⟩
        obtain ⟨i, hit, j, hjt, edge⟩ := cut _ prop ⟨a, memA _⟩
        have hj' : j ∈ A (n + 1) := by
          apply mem_filter.mpr
          refine ⟨mem_univ _, ?_⟩
          simpa only [sub_add_sub_cancel] using walkMenu_step edge (mem_filter.mp hit).2
        have inc : A n ⊂ A (n + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨grow _, fun e => hjt (e ▸ hj')⟩
        exact
          Or.inr (Nat.succ_le_of_lt ((ih.resolve_left notfull).trans_lt (card_lt_card inc)))
  have goal : A (Fintype.card I) = univ :=
    (prog _).resolve_right (by have := card_le_univ (A (Fintype.card I)); omega)
  intro j
  exact (mem_filter.mp (show j ∈ A (Fintype.card I) by rw [goal]; exact mem_univ _)).2
end U1.Chi.Descent
