/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A lower bound for the shifted gaps in the hook product

For a row difference `a` in `[0,s]`, the logarithmic gain over equal
rows is `log ((d+a)/d)`, where `d` is the difference of row indices.
Interpolate in `a`, then use the tangent in `d` at half the height.
The term linear in the centered gap cancels on summation.
-/

public section

namespace LiebAll.Cycles.Shape

open Real Finset

private theorem log_gap_tangent {h d s : ℝ} (hh : 0 < h) (hd : 0 < d) (hs : 0 ≤ s) :
    log ((h+2*s)/h) + 2*s*(h-2*d)/(h*(h+2*s)) ≤ log ((d+s)/d) := by
  have h₁ : 0 < (h+2*s)/h := by positivity
  have h₂ : 0 < (d+s)/d := by positivity
  have hb := log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [log_div h₁.ne' h₂.ne'] at hb
  have hr : (h+2*s)/h / ((d+s)/d) - 1 ≤ -(2*s*(h-2*d)/(h*(h+2*s))) := by
    field_simp
    nlinarith only [mul_nonneg hs (sq_nonneg (h-2*d))]
  linarith only [hb,hr]

theorem log_gap_lower {h d s a c : ℝ} (hh : 0 < h) (hd : 0 < d)
    (ha : 0 ≤ a) (hs : a ≤ s) (hc : s * c ≤ h * log ((h + 2 * s) / h)) :
    a*c/h + 2*a*(h-2*d)/(h*(h+2*s)) ≤ log ((d+a)/d) := by
  rcases (ha.trans hs).eq_or_lt with he | hp
  · have h₀ := ha.antisymm (hs.trans he.ge)
    rw [← h₀, add_zero, div_self hd.ne', log_one]
    simp
  have hb := log_gap_tangent hh hd hp.le
  have hi := strictConcaveOn_log_Ioi.concaveOn.2
    (show (d+s)/d ∈ Set.Ioi (0:ℝ) from by change 0 < _; positivity)
    (show (1:ℝ) ∈ Set.Ioi 0 from zero_lt_one)
    (div_nonneg ha hp.le) (sub_nonneg.mpr ((div_le_one hp).mpr hs))
    (by ring : a/s + (1-a/s) = 1)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero, mul_one] at hi
  rw [show a/s * ((d+s)/d) + (1-a/s) = (d+a)/d by field_simp; ring] at hi
  apply le_trans _ ((mul_le_mul_of_nonneg_left hb (div_nonneg ha hp.le)).trans hi)
  rw [mul_add (a/s)]
  apply add_le_add
  · generalize log ((h+2*s)/h) = z at hc ⊢
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hc ha]
  exact le_of_eq (by field_simp)

variable {h : ℕ}

private theorem centered_row (i : Fin h) :
    (∑ j ∈ Ioi i, ((h:ℝ) - 2*((j.val:ℝ)-i.val))) =
      ∑ j ∈ Iio i, ((h:ℝ) - 2*((i.val:ℝ)-j.val)) := by
  have ip := i.isLt
  have hu : Ioi i ∪ Iio i = univ.erase i := by
    ext j
    simp only [mem_union, mem_Ioi, mem_Iio, mem_erase, mem_univ, and_true, ne_iff_lt_or_gt, or_comm]
  have hd : Disjoint (Ioi i) (Iio i) :=
    disjoint_left.mpr fun _ hj hj' => (mem_Ioi.mp hj).not_ge (mem_Iio.mp hj').le
  have he : (∑ j ∈ Ioi i, ((j.val:ℝ)-i.val)) + (∑ j ∈ Iio i, ((j.val:ℝ)-i.val)) =
      ∑ j : Fin h, ((j.val:ℝ)-i.val) := by
    rw [← sum_union hd, hu, ← add_sum_erase _ _ (mem_univ i), sub_self, zero_add]
  have hs : (∑ j : Fin h, (j.val:ℝ)) * 2 = (h:ℝ) * (h-1:ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (j:ℝ)), ← Nat.cast_sum]
    have h₀ : 1 ≤ h := by omega
    exact_mod_cast (show ((↑((∑ j ∈ range h, j) * 2) : ℝ)) = h * ((h:ℝ)-1) by
      rw [sum_range_id_mul_two, Nat.cast_mul, Nat.cast_sub h₀, Nat.cast_one])
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, Fin.card_Ioi, Fin.card_Iio,
    card_univ, Fintype.card_fin, Nat.cast_sub (show i.val ≤ h-1 by omega),
    Nat.cast_sub (show 1 ≤ h by omega), Nat.cast_one, ← mul_sum] at he ⊢
  linarith only [he,hs]

theorem centered_sum (u : Fin h → ℝ) :
    (∑ i, ∑ j ∈ Ioi i, (u i-u j) * ((h:ℝ) - 2*((j.val:ℝ)-i.val))) = 0 := by
  simp only [sub_mul, sum_sub_distrib]
  rw [sub_eq_zero, sum_comm' (t' := univ) (s' := Iio) (t := Ioi)
    (f := fun i j => u j * ((h:ℝ) - 2*((j.val:ℝ)-i.val))) (by intros; simp)]
  simp only [← mul_sum, centered_row]

theorem sum_pos_le_differences (u : Fin h → ℝ) (hu : Antitone u) :
    (∑ i, max ((h:ℝ)*u i - ∑ j, u j) 0) ≤
      ∑ i, ∑ j ∈ Ioi i, (u i-u j) := by
  apply sum_le_sum
  intro i _
  apply max_le
  · have he : (h:ℝ)*u i - ∑ j, u j = ∑ j, (u i-u j) := by
      simp [sum_sub_distrib]
    rw [he, ← sum_add_sum_compl (Ioi i)]
    apply add_le_of_nonpos_right
    apply sum_nonpos
    intro j hj
    exact sub_nonpos.mpr (hu (not_lt.mp (mt mem_Ioi.mpr (mem_compl.mp hj))))
  exact sum_nonneg fun j hj => sub_nonneg.mpr (hu (mem_Ioi.mp hj).le)

/-- The total logarithmic gain in the Vandermonde denominator pays for
an extra slope `c` in all rows longer than the mean. -/
theorem gap_sum_ge (u : Fin h → ℝ) (hu : Antitone u) {s c : ℝ} (hh : 0 < h)
    (hs : ∀ i j, u i - u j ≤ s) (hc : 0 ≤ c)
    (hslope : s * c ≤ h * log (((h : ℝ) + 2 * s) / h)) :
    (∑ i, max ((h:ℝ)*u i - ∑ j, u j) 0) * c / h ≤
      ∑ i, ∑ j ∈ Ioi i, log ((((j.val:ℝ)-i.val)+(u i-u j))/((j.val:ℝ)-i.val)) := by
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sum_pos_le_differences u hu) hc) (Nat.cast_nonneg _))
  have he : 2*(∑ i, ∑ j ∈ Ioi i, (u i-u j) * ((h:ℝ) - 2*((j.val:ℝ)-i.val))) /
      ((h:ℝ)*(h+2*s)) = 0 := by rw [centered_sum, mul_zero, zero_div]
  rw [← add_zero (_ / (h:ℝ)), ← he]
  simp only [sum_mul, mul_sum, sum_div, ← sum_add_distrib, ← mul_assoc]
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  have hij := mem_Ioi.mp hj
  exact log_gap_lower (Nat.cast_pos.mpr hh) (sub_pos.mpr (Nat.cast_lt.mpr hij))
    (sub_nonneg.mpr (hu hij.le)) (hs i j) hslope

end LiebAll.Cycles.Shape
