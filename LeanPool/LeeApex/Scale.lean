/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Swap
public import LeanPool.LeeApex.Bills
public import LeanPool.LeeApex.Special

/-! Sum the seven terms over ordered edges. -/

@[expose] public section

noncomputable section
open Finset
namespace Apex

variable {n : ℕ}

theorem loss_total (G : Host n) (j : ℕ) : bill G (loss G j) ≤ 18 * j * (n : ℝ) ^ 4 := by
  unfold loss
  rw [bill_add, bill_add, bill_xz G (miss G (3 * j)), bill_yz G (miss G (5 * j))]
  have h3 := miss_total G (3 * j)
  have h5 := miss_total G (5 * j)
  push_cast at h3 h5
  linarith only [h3, h5, miss_total G j]

private theorem fee_total (G : Host n) (hn : 0 < n) (X : ℝ) (hx : 0 < X) :
    bill G (fun a x y _ _ => fee G X a x y) ≤ (mass G + 2 * X) / 3 := by
  have hm : (∑ x, ∑ y, B G x y) = mass G := by
    symm
    rw [mass, sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have haux (a x y : Fin n) :
      D G a x y * fee G X a x y ≤ (B G x y / n + 2 * (X / (n : ℝ) ^ 3)) / 3 := by
    have hb := B_nonneg G x y
    unfold fee
    rcases (D_nonneg G a x y).eq_or_lt with he | he
    · rw [← he, zero_mul]
      positivity
    exact le_of_eq (by field_simp)
  calc
    _ = ∑ a, ∑ x, ∑ y, D G a x y * fee G X a x y := by
      simp only [bill, D, sum_mul]
    _ ≤ ∑ _ : Fin n, ∑ x, ∑ y, (B G x y / n + 2 * (X / (n : ℝ) ^ 3)) / 3 :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => haux ..
    _ = _ := by
      simp only [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, hm]
      field_simp

theorem price_total (G : Host n) (j : ℕ) (hn : 0 < n) (X : ℝ) (hx : 0 < X) :
    bill G (price G j X) ≤ (n : ℝ) ^ 7 / X ^ 2 * total G j + 4 * mass G + 2 * X := by
  have hs := mul_le_mul_of_nonneg_left (unit_total G j) (by positivity : 0 ≤ (n : ℝ) ^ 7 / X ^ 2)
  have hb := fee_total G hn X hx
  unfold price
  simp only [bill_add]
  rw [bill_mul G _ (fun a x y z _ => unitScore G j a x y z),
    bill_xz G (fun a x y _ _ => fee G X a x y),
    bill_yz G (fun a x y _ _ => fee G X a x y),
    bill_xz G (toll G (3 * j)), bill_yz G (toll G (5 * j))]
  linarith only [hb, hs, toll_total G j, toll_total G (3 * j), toll_total G (5 * j)]

end Apex
