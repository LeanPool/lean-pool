/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.CorePieces
public import LeanPool.FonDerFlaass.AllOrders.ShiftedShort
public import LeanPool.FonDerFlaass.AllOrders.ShiftedShortSide
public import LeanPool.FonDerFlaass.AllOrders.ShiftedMiddle
public import LeanPool.FonDerFlaass.AllOrders.ShiftedLarge

/-!
# The shifted bound in the presence of a positive core

The threshold is `r = α + β - s`. At threshold zero both excesses equal one.
At threshold one the total estimate alone suffices. For larger thresholds
we separate the case of an undersized side before applying the two
complementary comparisons for `r ≤ 40` and `41 ≤ r`.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop} {A B C : Finset V}

open scoped Classical in
private theorem positive_threshold_zero (ho : oriented G)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) (t : ℤ) (ht : 0 < t)
    (ha : (A.card : ℤ) = t + 1) (hb : (B.card : ℤ) = t + 1) (hC : (C.card : ℤ) = t + 2)
    (hp : 0 < score G A B t) (hbest : bestCore G (A ∪ B ∪ C) A B t) :
    shiftedH3 G (A ∪ B ∪ C) t 2 + 3 * 2 * (2 - 1) < 3 * deficit G (A ∪ B ∪ C) (t + 2) + 6 := by
  have he : err G A B = 0 := by
    have he0 := err_nonneg G A B
    rw [score, ha, hb, add_sub_cancel_left] at hp
    omega
  obtain ⟨_, _, _, _, hext⟩ := shiftedBest_setup ho hd hc t 2 1 1 rfl (by decide)
    (by decide) ha hb hp hbest _ _ rfl rfl
  have hE := shiftedExterior_short (adj_symm0 ho) A B C t 1 1 ht hd ha hb
    (Or.inr (Or.inl ⟨by decide, by decide, rfl, hC⟩)) hext
  have hM := shiftedMixed4_lower ho hd C 0 0 le_rfl
    (le_min (arcs_nonneg G A) (arcs_nonneg G B)) (Or.inl le_rfl)
  have hR := shiftedRepair_eq ho hd hc t 2 1 1 ha hb (by omega)
  have hZ := shiftedBest_Z ho hd t 2 1 1 rfl (by decide) (by decide) ha hb hp hbest
  rw [he] at hZ hR
  have hm := mul_nonneg ht.le (miss_nonneg G A B)
  nlinarith only [hM, hR, hE, hZ, hm, deficit_nonneg G (A ∪ B ∪ C) (t + 2)]

open scoped Classical in
private theorem positive_threshold_one (ho : oriented G)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) (t s α β : ℤ) (ht : 0 < t)
    (hs : s = 1 ∨ s = 2) (hR : α + β = s + 1) (hα : 0 < α) (hβ : 0 < β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : (C.card : ℤ) = t + 2 * s - (α + β))
    (hp : 0 < score G A B t) (hbest : bestCore G (A ∪ B ∪ C) A B t) :
    shiftedH3 G (A ∪ B ∪ C) t s + 3 * s * (s - 1) < 3 * deficit G (A ∪ B ∪ C) (t + s) + 6 := by
  have h := shiftedBest_total ho hd hc t s (s + 1) α β ht hs hR.symm (by omega)
    hα hβ ha hb (by omega) hp hbest
  have hscore : 1 ≤ α * β - err G A B := by
    rw [score, ha, hb, add_sub_cancel_left, add_sub_cancel_left] at hp
    omega
  have hm := mul_nonneg ht.le (miss_nonneg G A B)
  have hk := mul_nonneg (show 0 ≤ (C.card : ℤ) by omega)
    (le_min (arcs_nonneg G A) (arcs_nonneg G B))
  have hD := deficit_nonneg G (A ∪ B ∪ C) (t + s)
  rcases hs with rfl | rfl <;> nlinarith only [h, hscore, hm, hk, hD]

open scoped Classical in
private theorem positive_threshold_two_up (ho : oriented G) (hclean : clean G)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) (r s c α β : ℤ)
    (hr : 2 ≤ r) (hs : s = 1 ∨ s = 2) (ht : 0 < r - s + c)
    (hab : α + β = r + s) (hα : 0 < α) (hle : α ≤ β)
    (ha : (A.card : ℤ) = r - s + c + α) (hb : (B.card : ℤ) = r - s + c + β)
    (hC : (C.card : ℤ) = c)
    (hp : 0 < score G A B (r - s + c)) (hbest : bestCore G (A ∪ B ∪ C) A B (r - s + c)) :
    shiftedH3 G (A ∪ B ∪ C) (r - s + c) s + 3 * s * (s - 1) <
      3 * deficit G (A ∪ B ∪ C) (r + c) + 6 := by
  by_cases hra : r ≤ (A.card : ℤ)
  · have hrb : r ≤ (B.card : ℤ) := by omega
    by_cases hR : r ≤ 40
    · exact shiftedBest_finite ho hclean hd hc r s c α β hr hR hs ht hab hα hle
        ha hb hC hra hrb hp hbest
    have h := shiftedBest_large ho hclean hd hc r s c α β (by omega) hs hab hα
      (hα.trans_le hle) ha hb hC hra hrb hp hbest
    exact lt_of_le_of_lt h (lt_add_of_pos_right _ (by decide))
  have hs2 : s = 2 := by omega
  have hc0 : c = 0 := by omega
  have hCard : C.card = 0 := by omega
  have hEmpty := card_eq_zero.mp hCard
  have ha' : (A.card : ℤ) = r - 1 := by omega
  have hb' : (B.card : ℤ) = 2 * r - 1 := by omega
  have hr' : 3 ≤ r := by omega
  rw [hs2, hc0, add_zero] at hp
  rw [hs2, hc0, add_zero, hEmpty, union_empty] at hbest ⊢
  rw [add_zero]
  exact shiftedBest_short_side ho hclean hd r hr' ha' hb' hp hbest

open scoped Classical in
theorem shifted_positive_bound (ho : oriented G) (hclean : clean G) (S : Finset V)
    (t s : ℤ) (ht : 0 < t) (hs : s = 1 ∨ s = 2) (hN : (S.card : ℤ) = 3 * t + 2 * s)
    (hposCore : hasCore G S t) :
    shiftedH3 G S t s + 3 * s * (s - 1) < 3 * deficit G S (t + s) + 6 := by
  obtain ⟨A, B, C, α, β, hS, hd, hc, hα, hle, ha, hb, hC, hp, hbest⟩ :=
    shifted_pieces_ordered S t s hN hposCore
  rw [hS]
  by_cases hz : α + β = s
  · have hs2 : s = 2 := by omega
    rw [hs2]
    exact positive_threshold_zero ho hd hc t ht (by omega) (by omega) (by omega) hp hbest
  by_cases hone : α + β = s + 1
  · exact positive_threshold_one ho hd hc t s α β ht hs hone hα (hα.trans_le hle)
      ha hb hC hp hbest
  let r := α + β - s
  let c := (C.card : ℤ)
  have hr : 2 ≤ r := by unfold r; omega
  have hab : α + β = r + s := by unfold r; omega
  have ht' : t = r - s + c := by unfold r c; omega
  rw [ht'] at ha hb hp hbest ⊢
  rw [show r - s + c + s = r + c by omega]
  exact positive_threshold_two_up ho hclean hd hc r s c α β hr hs (by omega)
    hab hα hle ha hb rfl hp hbest

end FonDerFlaassV2
