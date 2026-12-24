/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Support

/-! # Upper bounds for the two content moments

Fill the rows above the square from top to bottom, putting the entire
excess in the first rows that can accommodate it. For a given diagram
choose a threshold at the end of its row where the greedy profile has
a partial row. Each cell lost in moving to the greedy profile has
content below this threshold. Each gained cell has content above it.
-/

public section

namespace LiebAll.Cycles.Shape

open Finset Lieb

variable {n h w : ℕ}

/-- Width of row `i` after moving all excess cells as high as possible. -/
@[expose] def greedy (n h w i : ℕ) : ℕ := h + min (n-h*h-i*(w-h)) (w-h)

private theorem greedy_sum_aux (n h w j : ℕ) :
    (∑ i ∈ range j, greedy n h w i) + (n-h*h-j*(w-h)) = j*h + (n-h*h) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, greedy, Nat.succ_mul, Nat.succ_mul]
    omega

theorem greedy_sum (hs : h * h ≤ n) (hw : n ≤ h * w) :
    ∑ i ∈ range h, greedy n h w i = n := by
  have ha := greedy_sum_aux n h w h
  rw [Nat.mul_sub] at ha
  omega

private theorem greedy_before {i : ℕ} (hh : h ≤ w)
    (hi : i < (n - h * h) / (w - h)) : greedy n h w i = w := by
  have ht := (Nat.mul_le_mul_right (w-h) hi).trans (Nat.div_mul_le_self (n-h*h) (w-h))
  rw [Nat.succ_mul] at ht
  unfold greedy
  omega

private theorem greedy_after {i : ℕ} (hi : (n - h * h) / (w - h) < i) : greedy n h w i = h := by
  by_cases hh : h < w
  · have ht := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hh)).mp hi
    unfold greedy
    omega
  unfold greedy
  omega

private theorem row_compare (f : ℕ → ℝ) (c : ℝ) (x y : ℕ)
    (h₁ : ∀ j, y ≤ j → j < x → f j ≤ c)
    (h₂ : ∀ j, x ≤ j → j < y → c ≤ f j) :
    (∑ j ∈ range x, f j) - x*c ≤ (∑ j ∈ range y, f j) - y*c := by
  have he (z : ℕ) : (∑ j ∈ range z, f j) - z*c = ∑ j ∈ range z, (f j - c) := by
    simp [sum_sub_distrib]
  rw [he,he]
  rcases le_total x y with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h)
      fun j hj hx => sub_nonneg.mpr (h₂ j (not_lt.mp (mt mem_range.mpr hx)) (mem_range.mp hj))
  rw [← sum_range_add_sum_Ico _ h]
  exact add_le_of_nonpos_right (sum_nonpos fun j hj =>
    sub_nonpos.mpr (h₁ j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2))

theorem sum_cells (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ h) (f : ℕ × ℕ → ℝ) :
    ∑ z ∈ μ.cells, f z = ∑ i ∈ range h, ∑ j ∈ range (μ.rowLen i), f (i,j) :=
  sum_finset_product _ _ _ (YoungAux.mem_cells_iff_range μ hμ)

theorem content_le_greedy (μ : YoungDiagram) (hn : μ.card = n)
    (hμ : μ.colLen 0 ≤ h) (hs : h * h ≤ n) (hw : n ≤ h * w) (hhw : h ≤ w)
    (hu : ∀ i < h, h ≤ μ.rowLen i) (hwide : μ.rowLen 0 ≤ w) (p : ℕ) :
    (∑ z ∈ μ.cells, ((z.2:ℝ)-z.1)^p) ≤
      ∑ i ∈ range h, ∑ j ∈ range (greedy n h w i), ((j:ℝ)-i)^p := by
  let a := (n-h*h)/(w-h)
  let c := max ((μ.rowLen a:ℝ)-a) 0 ^ p
  have hr (i : ℕ) (hi : i ∈ range h) :
      (∑ j ∈ range (μ.rowLen i), ((j:ℝ)-i)^p) - μ.rowLen i * c ≤
        (∑ j ∈ range (greedy n h w i), ((j:ℝ)-i)^p) - greedy n h w i * c := by
    have hi' := mem_range.mp hi
    apply row_compare
    · intro j hj hj'
      have hai : a ≤ i := by
        by_contra! h'
        rw [greedy_before hhw h'] at hj
        exact hj'.not_ge (((μ.rowLen_anti 0 i (Nat.zero_le _)).trans hwide).trans hj)
      have hy := μ.rowLen_anti a i hai
      have hx : h ≤ greedy n h w i := Nat.le_add_right ..
      apply pow_le_pow_left₀
      · exact sub_nonneg.mpr (Nat.cast_le.mpr (hi'.le.trans (hx.trans hj)))
      exact le_max_of_le_left (sub_le_sub (Nat.cast_le.mpr (hj'.le.trans hy)) (Nat.cast_le.mpr hai))
    · intro j hj hj'
      have hia : i ≤ a := by
        by_contra! h'
        rw [greedy_after h'] at hj'
        exact hj'.not_ge ((hu i hi').trans hj)
      have hy := μ.rowLen_anti i a hia
      apply pow_le_pow_left₀ (le_max_right _ _)
      exact max_le (sub_le_sub (Nat.cast_le.mpr (hy.trans hj)) (Nat.cast_le.mpr hia))
        (sub_nonneg.mpr (Nat.cast_le.mpr (hi'.le.trans ((hu i hi').trans hj))))
  have ht := sum_le_sum hr
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← Nat.cast_sum, ← Nat.cast_sum,
    ← YoungAux.card_eq_sum_rowLen μ hμ, hn, greedy_sum hs hw] at ht
  rw [sum_cells μ hμ]
  exact (sub_le_sub_iff_right _).mp ht

end LiebAll.Cycles.Shape
