/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Word.SparsePair
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Free portions of a word beside neighboring marked occurrences -/

@[expose] public section

namespace Burnside495

open Finset

private theorem right_order {a b c d p : ℕ} (hac : a ≤ c) (hlen : 47 * p ≤ d - c)
    (hover : intersection a b c d < 16 * p) : b < d := by
  by_contra! h
  unfold intersection at hover
  rw [min_eq_right h, max_eq_right hac] at hover
  omega

private theorem left_unique {a b c d x y p q : ℕ} (hab : x < b) (hcd : x < d)
    (hby : b ≤ y) (hdy : d ≤ y) (hp : 47 * p ≤ b - a) (hq : 47 * q ≤ d - c)
    (hu : intersection a b x y < 15 * p) (hv : intersection c d x y < 15 * q)
    (hop : intersection a b c d < 16 * p) (hoq : intersection a b c d < 16 * q) : False := by
  unfold intersection at *
  rw [min_eq_left hby] at hu
  rw [min_eq_left hdy] at hv
  have hax : a ≤ x := by
    by_contra! h
    rw [max_eq_left h.le] at hu
    omega
  have hcx : c ≤ x := by
    by_contra! h
    rw [max_eq_left h.le] at hv
    omega
  rw [max_eq_right hax] at hu
  rw [max_eq_right hcx] at hv
  rcases le_total a c with h | h
  · rw [max_eq_right h] at hoq
    omega
  · rw [max_eq_left h] at hop
    omega

/-- A pair of adjacent free pieces has total normalized intersection mass
at most 46, provided each individual piece meets at most two counted marks. -/
theorem adjacent_free_mass {ι : Type*} (S : Finset ι)
    (l r p : ι → ℕ) (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hp : ∀ i ∈ S, 0 < p i) (hlen : ∀ i ∈ S, 47 * p i ≤ r i - l i)
    (hshort : ∀ i ∈ S, intersection (l i) (r i) x y < 15 * p i ∧
      intersection (l i) (r i) y z < 15 * p i)
    (hover : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      intersection (l i) (r i) (l j) (r j) < 16 * p i ∧
      intersection (l i) (r i) (l j) (r j) < 16 * p j)
    (hU : (S.filter (fun i => 0 < intersection (l i) (r i) x y)).card ≤ 2)
    (hV : (S.filter (fun i => 0 < intersection (l i) (r i) y z)).card ≤ 2) :
    (∑ i ∈ S, (intersection (l i) (r i) x z : ℚ) / p i) ≤ 46 := by
  classical
  let F (a b : ℕ) := S.filter fun i => 0 < intersection (l i) (r i) a b
  let w (a b : ℕ) (i : ι) : ℚ := (intersection (l i) (r i) a b : ℚ) / p i
  have whole (a b : ℕ) : (F a b).sum (w a b) = S.sum (w a b) := by
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have hz : intersection (l i) (r i) a b = 0 :=
      Nat.eq_zero_of_not_pos (fun hh => h (mem_filter.mpr ⟨hi, hh⟩))
    simp only [hz, Nat.cast_zero, zero_div]
  have bound (a b : ℕ) (i : ι) (hi : i ∈ S) (h : intersection (l i) (r i) a b < 15 * p i) :
      w a b i ≤ 15 := by
    apply (div_le_iff₀ (Nat.cast_pos'.mpr (hp i hi))).mpr
    exact_mod_cast h.le
  have position {a b : ℕ} {i : ι} (hi : i ∈ F a b) : l i < b ∧ a < r i ∧ a < b := by
    have hh := (mem_filter.mp hi).2
    change 0 < intersection (l i) (r i) a b at hh
    unfold intersection at hh
    omega
  have only_left {i : ι} (hu : i ∈ F x y) (hv : i ∉ F y z) (hy : y < z) : r i ≤ y := by
    have h := position hu
    by_contra! hh
    apply hv
    refine mem_filter.mpr ⟨(mem_filter.mp hu).1, ?_⟩
    unfold intersection
    omega
  have only_right {j : ι} (hu : j ∉ F x y) (hv : j ∈ F y z) (hx : x < y) : y ≤ l j := by
    have h := position hv
    by_contra! hh
    apply hu
    refine mem_filter.mpr ⟨(mem_filter.mp hv).1, ?_⟩
    unfold intersection
    omega
  have double {i j : ι} (hUi : i ∈ F x y) (hVi : i ∈ F y z)
      (hUj : j ∈ F x y) (hVj : j ∈ F y z) (hij : i ≠ j) (horder : l i ≤ l j) :
      (w x y i + w y z i) + (w x y j + w y z j) ≤ 46 := by
    have hi := (mem_filter.mp hUi).1
    have hj := (mem_filter.mp hUj).1
    have hov := hover i hi j hj hij
    have hend := right_order horder (hlen j hj) hov.2
    have hparts := crossing_parts_le_overlap (x := x) (z := z) horder hend.le
      (position hUj).1.le (position hVi).2.1.le
    simp only [w, ← add_div]
    apply two_crossing_charge (Nat.cast_nonneg' _) (Nat.cast_nonneg' _)
      (Nat.cast_pos'.mpr (hp i hi)) (Nat.cast_pos'.mpr (hp j hj))
      (bound x y i hi (hshort i hi).1) (bound y z j hj (hshort j hj).2)
    · exact_mod_cast hparts.trans hov.1.le
    · exact_mod_cast hparts.trans hov.2.le
  have split : S.sum (w x z) = (F x y).sum (w x y) + (F y z).sum (w y z) := by
    rw [whole, whole, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have he : intersection (l i) (r i) x z =
        intersection (l i) (r i) x y + intersection (l i) (r i) y z := by
      unfold intersection
      omega
    simp only [w, he, Nat.cast_add, add_div]
  apply split.le.trans
  apply sparse_pair_charge _ _ _ _ hU hV
  · intro i hi
    exact bound x y i (mem_filter.mp hi).1 (hshort i (mem_filter.mp hi).1).1
  · intro i hi
    exact bound y z i (mem_filter.mp hi).1 (hshort i (mem_filter.mp hi).1).2
  · intro hs ht
    obtain ⟨i, j, hij, hpair⟩ := card_eq_two.mp hs
    change F x y = {i, j} at hpair
    have hi : i ∈ F x y := hpair ▸ mem_insert_self _ _
    have hj : j ∈ F x y := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
    have hvs : (F y z).Nonempty := card_pos.mp (ht ▸ Nat.zero_lt_succ 1)
    obtain ⟨v, hv⟩ := hvs
    have hy := (position hv).2.2
    by_cases hVi : i ∈ F y z
    · exact ⟨i, hi, hVi⟩
    by_cases hVj : j ∈ F y z
    · exact ⟨j, hj, hVj⟩
    have hsi := (mem_filter.mp hi).1
    have hsj := (mem_filter.mp hj).1
    have hvv := hover i hsi j hsj hij
    exact (left_unique (position hi).2.1 (position hj).2.1 (only_left hi hVi hy)
      (only_left hj hVj hy) (hlen i hsi) (hlen j hsj) (hshort i hsi).1
      (hshort j hsj).1 hvv.1 hvv.2).elim
  · intro i j hUi hVi hUj hVj hij
    rcases le_total (l i) (l j) with h | h
    · exact double hUi hVi hUj hVj hij h
    · rw [add_comm (w x y i + _)]
      exact double hUj hVj hUi hVi hij.symm h
  · intro i k j hUi hVi hUk hVk hUj hVj
    have hi := (mem_filter.mp hUi).1
    have hk := (mem_filter.mp hUk).1
    have hj := (mem_filter.mp hVj).1
    have hik : i ≠ k := fun h => hVi (h ▸ hVk)
    have hkj : k ≠ j := fun h => hUj (h ▸ hUk)
    have h₁ := hover i hi k hk hik
    have h₂ := hover k hk j hj hkj
    have hby := only_left hUi hVi (position hVk).2.2
    have hye := only_right hUj hVj (position hUk).2.2
    have hak : l i ≤ l k := by
      by_contra! h
      have hh := right_order h.le (hlen i hi) (hover k hk i hi hik.symm).2
      exact (not_lt_of_ge (hby.trans (position hVk).2.1.le)) hh
    have hfj : r k ≤ r j := (right_order ((position hUk).1.le.trans hye) (hlen j hj) h₂.2).le
    simp only [w, ← add_div]
    apply (le_trans · (show (45 : ℚ) ≤ 46 from Nat.cast_le.mpr (Nat.le_succ 45)))
    exact three_mark_mass hak hfj hxy hyz (position hUi).2.1 hby (position hUk).1
      (position hVk).2.1 hye (position hVj).1 (hp i hi) (hp k hk) (hp j hj)
      (hlen i hi) (hlen k hk) (hlen j hj) (hshort i hi).1 (hshort k hk).1 (hshort k hk).2
      (hshort j hj).2 h₁.1 h₁.2 h₂.1 h₂.2

end Burnside495
