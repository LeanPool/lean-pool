/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Bins

/-! # Packing a subset of the items, one bin at a time -/
@[expose] public section

namespace SlotTree.Bins
open Finset
noncomputable section

variable {I : Type} {s : Finset I} {w : I → ℕ} {C b : ℕ}

open scoped Classical in
/-- A capacity-constrained placement of only the labels in a specified subset. -/
def Place (C : ℕ) (w : I → ℕ) (s : Finset I) (b : ℕ) :=
  ∃ f : I → ℕ, (∀ i ∈ s, f i < b) ∧
    ∀ j, (∑ i ∈ s, if f i = j then w i else 0) ≤ C

open scoped Classical in
theorem Place.total [Fintype I] (h : Place C w univ b) : Packs C w b := by
  obtain ⟨f, hf, cap⟩ := h
  refine ⟨fun i => ⟨f i, hf i (mem_univ i)⟩, ?_⟩
  intro u
  apply le_trans _ (cap u.val)
  apply sum_le_sum
  intro i _
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

open scoped Classical in
theorem Place.more (h : Place C w s b) {d : ℕ} (le : b ≤ d) : Place C w s d := by
  obtain ⟨f, hf, cap⟩ := h
  exact ⟨f, fun i hi => (hf i hi).trans_le le, cap⟩

variable [DecidableEq I]

open scoped Classical in
theorem Place.add (h : Place C w s b) (A : Finset I) (legal : ∑ i ∈ A, w i ≤ C) :
    Place C w (A ∪ s) (b + 1) := by
  obtain ⟨f, hf, cap⟩ := h
  let g := fun i => if i ∈ A then b else f i
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    have := mem_union.mp hi
    unfold g
    split <;> first | omega | exact (hf i (this.resolve_left (by assumption))).trans (by omega)
  · intro u
    rw [← sum_filter]
    by_cases hu : u = b
    · refine le_trans (sum_le_sum_of_subset ?_) legal
      intro i hi
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
      by_contra hn
      have := hf i ((mem_union.mp h₁).resolve_left hn)
      simp [g, hn, hu] at h₂
      omega
    · specialize cap u
      rw [← sum_filter] at cap
      refine le_trans (sum_le_sum_of_subset ?_) cap
      intro i hi
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
      have hn : i ∉ A := by intro ha; exact hu (by simpa [g, ha] using h₂.symm)
      exact mem_filter.mpr ⟨(mem_union.mp h₁).resolve_left hn, by simpa [g, hn] using h₂⟩

open scoped Classical in
theorem Place.triple (h : Place C w s b) (x y z : I) (fit : w x + w y + w z ≤ C) :
    Place C w (insert x (insert y (insert z s))) (b + 1) := by
  have two : ∑ i ∈ ({y, z} : Finset I), w i ≤ w y + w z := by
    by_cases he : y = z
    · simp [he]
    · simp [he]
  have three : ∑ i ∈ ({x, y, z} : Finset I), w i ≤ C := by
    by_cases he : x ∈ ({y, z} : Finset I)
    · rw [insert_eq_of_mem he]
      omega
    · rw [sum_insert he]
      omega
  simpa only [insert_union, singleton_union] using h.add _ three

omit [DecidableEq I] in
theorem pairs (range : TwoThree C w) (s : Finset I) (b : ℕ) (size : s.card ≤ 2 * b) :
    Place C w s b := by
  classical
  induction b generalizing s with
  | zero =>
    have : s = ∅ := card_eq_zero.mp (by omega)
    subst s
    exact ⟨fun _ => 0, by simp⟩
  | succ b ih =>
    let m := min 2 s.card
    obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (show m ≤ s.card from min_le_right _ _)
    have fit : ∑ i ∈ A, w i ≤ C := by
      have hh := sum_le_sum (s := A) fun i _ => (range i).2.le
      rw [← mul_sum, sum_const, smul_eq_mul] at hh
      have h := Nat.mul_le_mul_right C (show A.card ≤ 2 by rw [hc]; exact min_le_left _ _)
      omega
    have h := ih (s \ A) (by rw [card_sdiff_of_subset hA, hc]; unfold m; omega)
    have eq : A ∪ (s \ A) = s := by ext i; simp; grind
    rw [← eq]
    exact h.add _ fit

end
end SlotTree.Bins
