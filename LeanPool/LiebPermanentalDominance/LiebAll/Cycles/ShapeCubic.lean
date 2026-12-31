/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.RowArea
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field

/-! # Uniform bounds on the first moment and the hook product -/

public section

namespace LiebAll.Cycles.Shape

open Finset Lieb YoungDiagram Real

variable {n h : ℕ} {w c Z : ℝ}

private theorem cubic {a b x y : ℝ} (ha : 0 ≤ a)
    (hy : 0 ≤ y) (hs : b * x ^ 2 ≤ a * y) :
    27*b*(a*x*y-b*x^3)^2 ≤ 4*a^3*y^3 := by
  have hp : 0 ≤ 4*a*y - 3*b*x^2 := by linarith only [mul_nonneg ha hy, hs]
  nlinarith only [mul_nonneg hp (sq_nonneg (a*y-3*b*x^2))]

theorem linear_upper (p : Nat.Partition n)
    (he : (ofPartition p).colLen 0 = h)
    (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    (hw : ((ofPartition p).rowLen 0 : ℝ) ≤ w * h)
    (hs : h * h ≤ n) (hc : 0 ≤ c) (ht : 4 * (w + 1) ^ 2 ≤ 27 * c ^ 2) :
    2*(contentSum p : ℝ) ≤ c*n*sqrt n := by
  have hu := rowArea_le (ofPartition p) (card_ofPartition _) he hrow hw
  have hl := columnArea_lower (ofPartition p) he hrow
  rw [contentSum_area]
  apply le_trans (sub_le_sub hu hl)
  rw [show (w+1)*h*n - w*(h:ℝ)^3 - h^3 = (w+1)*(1*h*n-1*(h:ℝ)^3) by ring]
  apply le_of_sq_le_sq _ (by positivity)
  have hs' : (1:ℝ)*(h:ℝ)^2 ≤ 1*n := by simpa only [one_mul,sq] using
    (show (h:ℝ)*h ≤ n by exact_mod_cast hs)
  have hb := cubic zero_le_one (Nat.cast_nonneg _) hs'
  rw [mul_pow, mul_pow _ (sqrt _), sq_sqrt (Nat.cast_nonneg _), mul_pow c]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (w+1)),
    mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 3)]

theorem hook_average (μ : YoungDiagram) (hn : μ.card = n) (hn' : 0 < n)
    (he : μ.colLen 0 = h) (hrow : ∀ i < h, h ≤ μ.rowLen i)
    (hw : (μ.rowLen 0 : ℝ) ≤ w * h) (hw' : 0 < w) (hs : h * h ≤ n)
    (hc : (w + 2) ^ 3 ≤ 27 * w * c) :
    ((∑ x ∈ μ.cells, (hookLength μ x:ℝ)) / n)^2 ≤ c*n := by
  have hu := rowArea_le μ hn he hrow hw
  have hv := columnArea_upper μ hn he
  have ht : 2*(∑ x ∈ μ.cells, (hookLength μ x:ℝ)) ≤
      (w+2)*h*n - w*(h:ℝ)^3 := by
    rw [hookLength_area]
    linarith only [hu,hv]
  have hm : 0 ≤ ∑ x ∈ μ.cells, (hookLength μ x:ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hs' : (h:ℝ)^2 ≤ n := by rw [sq]; exact_mod_cast hs
  have h₁ := cubic (by positivity : 0 ≤ w+2) (Nat.cast_nonneg n)
    (show w*(h:ℝ)^2 ≤ (w+2)*n by nlinarith)
  rw [div_pow, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hw'
  linarith only [h₁, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) hw'.le,
    mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 3)]

private theorem prod_le_avg_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : 0 < s.card) (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, f i) ≤ ((∑ i ∈ s, f i) / s.card)^s.card := by
  let m := (∑ i ∈ s, f i)/s.card
  have hp : 0 < m := div_pos (sum_pos hf (card_pos.mp hs)) (Nat.cast_pos.mpr hs)
  have hi (i : ι) (h : i ∈ s) : log (f i) - log m ≤ f i / m - 1 := by
    rw [← log_div (hf i h).ne' hp.ne']
    exact log_le_sub_one_of_pos (div_pos (hf i h) hp)
  apply (log_le_log_iff (prod_pos hf) (pow_pos hp _)).mp
  rw [log_prod (fun i h => (hf i h).ne'), log_pow]
  have h := sum_le_sum hi
  rw [sum_sub_distrib,sum_sub_distrib, ← sum_div, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, div_eq_iff hp.ne' |>.mpr
      (show ∑ i ∈ s, f i = (s.card:ℝ)*m by unfold m; field_simp), sub_self] at h
  exact sub_nonpos.mp h

theorem hook_exp_bound (μ : YoungDiagram) (hn : μ.card = n) (hn' : 0 < n)
    (he : μ.colLen 0 = h) (hrow : ∀ i < h, h ≤ μ.rowLen i)
    (hw : (μ.rowLen 0 : ℝ) ≤ w * h) (hw' : 0 < w) (hs : h * h ≤ n)
    (hc : (w + 2) ^ 3 ≤ 27 * w * exp (Z - 1)) :
    (n.factorial:ℝ) / (sytCount μ:ℝ)^2 ≤ exp (Z*n) := by
  let p := ∏ x ∈ μ.cells, (hookLength μ x:ℝ)
  have hpos : 0 < p := prod_hookLength_pos μ
  have hprod := prod_le_avg_pow μ.cells (fun x => (hookLength μ x:ℝ))
    (show 0 < μ.cells.card by change 0 < μ.card; omega)
    (fun x hx => Nat.cast_pos.mpr (hookLength_pos hx))
  rw [show μ.cells.card = n from hn] at hprod
  have hp : p^2 ≤ (exp (Z-1)*n)^n := by
    apply le_trans (pow_le_pow_left₀ hpos.le hprod 2)
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (hook_average μ hn hn' he hrow hw hw' hs hc) n
  have hf : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsyt : (sytCount μ:ℝ) * p = (n.factorial:ℝ) := by
    have h' := sytCount_mul_prod_hookLength μ
    rw [hn] at h'
    unfold p
    exact_mod_cast h'
  calc
    _ = p^2 / n.factorial := by
      rw [(eq_div_iff hpos.ne').mpr hsyt]
      field_simp
    _ ≤ (exp (Z-1)*n)^n / n.factorial := div_le_div_of_nonneg_right hp hf.le
    _ ≤ exp (Z-1)^n * exp n := by
      rw [mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp n (Nat.cast_nonneg _) _)
        (by positivity)
    _ = _ := by rw [← exp_natCast_mul, ← exp_add]; congr 1; ring

end LiebAll.Cycles.Shape
