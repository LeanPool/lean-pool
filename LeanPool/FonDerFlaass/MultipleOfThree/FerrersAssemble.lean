/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersMissing

/-! # Ferrers Assemble -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
theorem ferrers_slot_pos (k c z : ℤ) :
    fslot k c z = fslot (max 0 k) c z := by unfold fslot; omega

open scoped Classical in
theorem ferrers_internal_row (G : V → V → Prop) (A B : Finset V) (idx : V → ℕ)
    (a : V) (ha : a ∈ A) (r : ℕ) (ho : oriented G)
    (hi : Set.InjOn idx (A : Set V)) :
    (∑ j ∈ Ico (idx a + 1) r, fInternalLoss j (deg G B a) (deg G A a).toNat) ≤
      fLateOut G A idx a * max 0 ((r : ℤ) - 1 - deg G B a) +
      fEarlyOut G A idx a * max 0 ((r : ℤ) - 1 - (deg G B a + fMiss G B a)) +
      fMiss G B a * min (fEarlyOut G A idx a) (max 0 ((r : ℤ) - 1 - idx a)) := by
  let f := fLateOut G A idx a
  let b := fEarlyOut G A idx a
  let m := fMiss G B a
  have hf : 0 ≤ f := deg_nonneg _ _ _
  have hb : 0 ≤ b := deg_nonneg _ _ _
  have hm : 0 ≤ m := sum_nonneg fun _ _ => bit_nonneg _
  have hx := deg_nonneg G B a
  have hs : (deg G A a).toNat = f.toNat + b.toNat := by
    have hh := ferrers_deg_split G A idx ho hi a ha
    change deg G A a = f + b at hh
    omega
  rw [ferrers_slot_sum _ _ _ _ hx, hs]
  simp only [Nat.cast_add]
  have hk : (r : ℤ) - ((idx a: ℤ) + (1 : ℕ)) = (r : ℤ) - 1 - idx a := by push_cast; ring
  rw [hk]
  simp_rw [ferrers_slot_pos ((r : ℤ) - 1 - idx a)]
  have hp := ferrers_slot_partition (max 0 ((r : ℤ) - 1 - idx a)) ((r : ℤ) - 1)
    (deg G B a) m.toNat f.toNat b.toNat (le_max_left _ _)
  rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hf, Int.toNat_of_nonneg hb] at hp
  exact hp

open scoped Classical in
theorem ferrers_no_arcs_independent (G : V → V → Prop) (B : Finset V)
    (hb : arcs G B = 0) :
    (∀ b ∈ B, deg G B b = 0) ∧ (∀ b ∈ B, ∀ d ∈ B, ¬adj G b d) := by
  have hdeg (b : V) (h : b ∈ B) : deg G B b = 0 := by
    have hh := single_le_sum (fun d (_ : d ∈ B) => deg_nonneg G B d) h
    change deg G B b ≤ arcs G B at hh
    rw [hb] at hh
    exact le_antisymm hh (deg_nonneg _ _ _)
  have hg (b : V) (h : b ∈ B) (d : V) (hd : d ∈ B) : ¬ G b d := by
    intro hh
    have h' := single_le_sum (fun v (_ : v ∈ B) => bit_nonneg (G b v)) hd
    change bit (G b d) ≤ deg G B b at h'
    simp [hdeg b h, bit, hh] at h'
  exact ⟨hdeg, fun b hb d hd => fun ha => ha.elim (hg b hb d hd) (hg d hd b hb)⟩

open scoped Classical in
theorem ferrers_assemble (G : V → V → Prop) (A B : Finset V) (idx : V → ℕ) (r : ℕ)
    (ho : oriented G) (hc : clean G) (hd : Disjoint A B) (hb : arcs G B = 0)
    (hr : 1 ≤ r) (hra : r ≤ A.card)
    (hi : Set.InjOn idx (A : Set V)) (hidx : ∀ a ∈ A, idx a < A.card)
    (hcard : ∀ j ≤ A.card, (fPrefix A idx j).card = j)
    (hmono : ∀ a ∈ A, ∀ b ∈ A, idx a < idx b →
      deg G B a + fMiss G B a ≤ deg G B b + fMiss G B b)
    (hcol : (∑ j ∈ range r, ∑ b ∈ B,
        min (fIn G (fPrefix A idx j) b) (deg G (A \ fPrefix A idx j) b)) =
      ∑ a ∈ A, ∑ b ∈ fFill G B a,
        min ((r - 1 - idx a : ℕ) : ℤ) (deg G (fAhead A idx a) b)) :
    3 * qsum G (A ∪ B) r ≥ (r : ℤ) * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G A B := by
  obtain ⟨hB, hB'⟩ := ferrers_no_arcs_independent G B hb
  let c := r - 1
  let U := fPrefix A idx c
  have hca : c ≤ A.card := by omega
  have hcut := ferrers_sum_cut G A B idx r ho hd hB (fun j hj => hcard j (by omega))
  rw [hcol] at hcut
  have hzero :
      (∑ a ∈ A, ∑ b ∈ fFill G B a,
        min ((r - 1 - idx a : ℕ) : ℤ) (deg G (fAhead A idx a) b)) =
        ∑ a ∈ U, ∑ b ∈ fFill G B a,
          min ((r - 1 - idx a : ℕ) : ℤ) (deg G (fAhead A idx a) b) := by
    unfold U fPrefix
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases ha : idx a < c
    · rw [ite_eq_left ha]
    · have hn : r - 1 - idx a = 0 := by omega
      rw [ite_eq_right ha, hn, Nat.cast_zero]
      simp only [min_eq_left (deg_nonneg _ _ _), sum_const_zero]
  rw [hzero] at hcut
  have hp :=
    sum_le_sum (s := U) (fun a ha =>
      ferrers_pivot_full G A B idx a (mem_filter.mp ha).1 ((r - 1 - idx a : ℕ) : ℤ) (c : ℤ)
        (by omega) (by omega) ho hc hd hB' (hmono a (mem_filter.mp ha).1))
  simp only [sum_add_distrib] at hp
  have hm₁ :
      (∑ a ∈ U, ((r - 1 - idx a : ℕ) : ℤ) * fMiss G B a) ≤
        ∑ a ∈ A, ((r - 1 - idx a : ℕ) : ℤ) * fMiss G B a :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      mul_nonneg (by omega) (sum_nonneg fun _ _ => bit_nonneg _))
  have hs :
      (∑ a ∈ U, ((r - 1 - idx a : ℕ) : ℤ) * max 0 (deg G B a - (c : ℤ))) ≤
        ∑ a ∈ A, ∑ j ∈ Ico (idx a + 1) r, fdef (deg G B a) j := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      mul_nonneg (by omega) (le_max_left _ _)))
    apply sum_le_sum
    intro a ha
    have he : ((r - 1 - idx a : ℕ) : ℤ) = max 0 ((r : ℤ) - 1 - idx a) := by omega
    have h : (c : ℤ) = (r : ℤ) - 1 := by omega
    rw [he, h]
    exact ferrers_slack_budget r (idx a) (deg G B a)
  have hc₁ :
      (∑ a ∈ U, min (deg G B a) (c : ℤ) * fLate G A idx a) ≤
        ∑ a ∈ A, fLate G A idx a * min (deg G B a) (c : ℤ) := by
    simp_rw [mul_comm (min _ _)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      mul_nonneg (deg_nonneg _ _ _) (le_min (deg_nonneg _ _ _) (by omega)))
  have hi₁ := sum_le_sum (s:=A) (fun a ha => ferrers_internal_row G A B idx a ha r ho hi)
  have hdiff : (c : ℤ) = (r : ℤ) - 1 := by omega
  simp only [sum_add_distrib, ←hdiff] at hi₁
  have hmiss := ferrers_missing_pay G A B idx c hidx hcard hca
  change (∑ u ∈ U, ∑ v ∈ fNonAdj G (fAhead A idx u) u, fMiss G B v) +
    (∑ v ∈ A, fMiss G B v * min (fEarlyOut G A idx v) (max 0 ((c : ℤ) - idx v))) ≤ _ at hmiss
  have harc := ferrers_arc_cost G A idx (deg G B)
    (fun a => deg G B a + fMiss G B a) (c : ℤ) ho hi (by omega) (fun a _ => deg_nonneg _ _ _)
    (fun a ha b hbb h => le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => bit_nonneg _))
      (hmono a ha b hbb h))
  simp only [sum_add_distrib] at harc
  apply ferrers_finish G A B r hb
  rw [←hdiff, mul_add]
  linarith only [hcut, hp, hm₁, hs, hc₁, hi₁, hmiss, harc]

end Fdf
