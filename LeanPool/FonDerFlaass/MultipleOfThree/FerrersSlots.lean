/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersBasic

/-! # Ferrers Slots -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

open scoped Classical in
/-- Clip the available capacity above `x` to the interval from zero to `k`. -/
def fslot (k c x : ℤ) : ℤ := max 0 (min k (c - x))

open scoped Classical in
theorem ferrers_slot_anti (k c x y : ℤ) (h : x ≤ y) :
    fslot k c y ≤ fslot k c x := by
  unfold fslot
  exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left h _))

open scoped Classical in
theorem ferrers_slot_cap (k c x : ℤ) (hk : 0 ≤ k) :
    fslot k c x ≤ k := max_le hk (min_le_left _ _)

open scoped Classical in
theorem ferrers_slot_step (k c x : ℤ) (hk : 0 ≤ k) :
    fslot k c x - fslot k c (x + 1) = bit (c - k ≤ x ∧ x < c) := by
  unfold fslot bit
  by_cases h1 : c - k ≤ x
  · by_cases h2 : x < c
    · rw [min_eq_right (by omega : c - x ≤ k), min_eq_right (by omega : c - (x + 1) ≤ k),
        max_eq_right (by omega : 0 ≤ c - x), max_eq_right (by omega : 0 ≤ c - (x + 1)),
        ite_eq_left ⟨h1, h2⟩]
      ring
    · rw [min_eq_right (by omega : c - x ≤ k), min_eq_right (by omega : c - (x + 1) ≤ k),
        max_eq_left (by omega : c - x ≤ 0), max_eq_left (by omega : c - (x + 1) ≤ 0)]
      simp [h2]
  · rw [min_eq_left (by omega : k ≤ c - x), min_eq_left (by omega : k ≤ c - (x + 1)),
      max_eq_right hk]
    simp [h1]

open scoped Classical in
theorem ferrers_slot_indicator_count (k c x : ℤ) (hk : 0 ≤ k) (S : Finset ℕ) :
    (∑ l ∈ S, bit (c - k ≤ x + (l : ℤ) ∧ x + (l : ℤ) < c)) ≤ min (S.card : ℤ) k := by
  rw [le_min_iff]
  constructor
  · calc
      _ ≤ ∑ _l ∈ S, (1 : ℤ) := sum_le_sum fun z _ => bit_le_one _
      _ = _ := by simp
  · let P : Finset ℕ := S.filter fun (l : ℕ) => c - k ≤ x + (l : ℤ) ∧ x + (l : ℤ) < c
    have hP : ((P.card : ℤ)) = ∑ l ∈ S, bit (c - k ≤ x + (l : ℤ) ∧ x + (l : ℤ) < c) := by
      calc
        _ = ∑ _l ∈ P, (1 : ℤ) := by simp
        _ = _ := by
          unfold P
          rw [sum_filter]
          apply sum_congr rfl
          intro l _
          by_cases h : c - k ≤ x + (l : ℤ) ∧ x + (l : ℤ) < c <;> simp [bit, h]
    let F : ℕ ↪ ℤ := ⟨fun n => x + (n : ℤ), fun a b (h : x + (a : ℤ) = x + (b : ℤ)) => by omega⟩
    have hs : P.map F ⊆ Ico (c - k) c := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
      exact mem_Ico.mpr (mem_filter.mp hw).2
    have h := card_le_card hs
    rw [card_map, Int.card_Ico] at h
    rw [←hP]
    omega

open scoped Classical in
theorem ferrers_slot_shift (k c x : ℤ) (hk : 0 ≤ k) (S : Finset ℕ) (m : ℕ) :
    (∑ l ∈ S, (fslot k c (x + (l : ℤ)) - fslot k c (x + m + (l : ℤ)))) ≤
      (m : ℤ) * min (S.card : ℤ) k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := ferrers_slot_indicator_count k c (x + m) hk S
    have hid (l : ℕ) : fslot k c (x + (m + 1: ℕ) + (l : ℤ)) =
        fslot k c ((x + m + (l : ℤ)) + 1) := by
      congr 1
      push_cast
      linarith
    simp_rw [hid]
    simp_rw [show ∀ l : ℕ,
        fslot k c (x + (l : ℤ)) - fslot k c (x + m + (l : ℤ) + 1) =
          (fslot k c (x + (l : ℤ)) - fslot k c (x + m + (l : ℤ))) +
            (fslot k c (x + m + (l : ℤ)) - fslot k c (x + m + (l : ℤ) + 1)) from fun _ => by ring]
    rw [sum_add_distrib]
    simp_rw [ferrers_slot_step k c _ hk]
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih hstep

open scoped Classical in
theorem ferrers_slot_sum (r u : ℕ) (x : ℤ) (q : ℕ) (hx : 0 ≤ x) :
    (∑ j ∈ Ico u r, fInternalLoss j x q) =
      ∑ l ∈ range q, fslot ((r : ℤ) - u) ((r : ℤ) - 1) (x + l) := by
  unfold fInternalLoss
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  let a : ℕ := (x + (l : ℤ) + 1).toNat
  have ha : (a : ℤ) = x + l + 1 := Int.toNat_of_nonneg (by omega)
  have hf : (Ico u r).filter (fun j : ℕ => x + (l : ℤ) < (j : ℤ)) = Ico (max u a) r := by
    ext j
    simp only [mem_filter, mem_Ico, max_le_iff]
    omega
  change (∑ j ∈ Ico u r, bit (x + (l : ℤ) < (j : ℤ))) = _
  rw [show (∑ j ∈ Ico u r, bit (x + (l : ℤ) < (j : ℤ))) =
      ((Ico u r).filter (fun j : ℕ => x + (l : ℤ) < (j : ℤ))).card by
    symm
    calc
      _ = ∑ _ ∈ (Ico u r).filter (fun j : ℕ => x + (l : ℤ) < (j : ℤ)), (1 : ℤ) := by simp
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases h : x + (l : ℤ) < (j : ℤ) <;> simp [bit, h]]
  rw [hf, Nat.card_Ico]
  unfold fslot
  omega

open scoped Classical in
theorem ferrers_slot_cap_value (k c x : ℤ) : fslot k c x ≤ max 0 (c - x) := by
  unfold fslot
  exact max_le_max le_rfl (min_le_right _ _)

open scoped Classical in
theorem ferrers_slot_partition (k c x : ℤ) (m fwd bwd : ℕ) (hk : 0 ≤ k) :
    (∑ l ∈ range (fwd + bwd), fslot k c (x + l)) ≤
    (fwd : ℤ) * max 0 (c - x) + (bwd : ℤ) * max 0 (c - (x + m)) +
      (m : ℤ) * min (bwd : ℤ) k := by
  rw [sum_range_add]
  have h₁ : (∑ l ∈ range fwd, fslot k c (x + l)) ≤
      (fwd : ℤ) * max 0 (c - x) := by
    calc
      _ ≤ ∑ _l ∈ range fwd, max 0 (c - x) := by
        apply sum_le_sum
        intro l _
        exact (ferrers_slot_anti k c x (x + l) (by omega)).trans (ferrers_slot_cap_value _ _ _)
      _ = _ := by simp
  have h₂ : (∑ l ∈ range bwd, fslot k c ((x + fwd) + m + l)) ≤
      (bwd : ℤ) * max 0 (c - (x + m)) := by
    calc
      _ ≤ ∑ _l ∈ range bwd, max 0 (c - (x + m)) := by
        apply sum_le_sum
        intro l _
        exact (ferrers_slot_anti k c (x + m) ((x + fwd) + m + l) (by omega)).trans
          (ferrers_slot_cap_value _ _ _)
      _ = _ := by simp
  have h₃ := ferrers_slot_shift k c (x + fwd) hk (range bwd) m
  rw [sum_sub_distrib, card_range, sub_le_iff_le_add] at h₃
  push_cast
  simp only [←add_assoc]
  have hh := add_le_add h₁ (h₃.trans (add_le_add le_rfl h₂))
  linarith only [hh]

open scoped Classical in
theorem ferrers_slot_arc_bound (c x y : ℤ) (_hc : 0 ≤ c) (_hx : 0 ≤ x) (h : x ≤ y) :
    min x c + max 0 (c - y) ≤ c := by omega

end Fdf
