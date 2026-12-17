/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Moments

/-! # A uniform upper bound on the squared contents -/

public section

namespace LiebAll.Cycles.Shape

open Lieb YoungDiagram Finset

variable {h n i x : ℕ} {w U : ℝ}

theorem square_sum (h : ℕ) :
    6 * (∑ i ∈ range h, ∑ j ∈ range h, ((j:ℝ)-i)^2) = (h:ℝ)^4 - h^2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have he : (∑ i ∈ range h, ((h:ℝ)-i)^2) = ∑ j ∈ range h, ((j:ℝ)-h)^2 :=
      sum_congr rfl fun _ _ => by ring
    rw [sum_range_succ, sum_range_succ _ h, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
    simp_rw [sum_range_succ _ h]
    rw [sum_add_distrib, he, mul_add, mul_add, ih, row_quadratic]
    push_cast
    ring

private theorem tail_sq_sum (hi : i < h) (hx : h ≤ x) :
    3 * (∑ j ∈ Ico h x, ((j:ℝ)-i)^2) ≤ (x:ℝ)^3 - h^3 := by
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    have hh : (i:ℝ) ≤ x := Nat.cast_le.mpr (hi.le.trans hx)
    rw [sum_Ico_succ_top hx, mul_add, Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, pow_le_pow_left₀ (sub_nonneg.mpr hh)
      (sub_le_self (x:ℝ) (Nat.cast_nonneg i)) 2, Nat.cast_nonneg x (α := ℝ)]

theorem row_le_sq_sum (hi : i < h) (hx : h ≤ x) (hw : (x : ℝ) ≤ w * h) :
    6 * (∑ j ∈ range x, ((j:ℝ)-i)^2) ≤ 6 * (∑ j ∈ range h, ((j:ℝ)-i)^2) +
      2*(w^2+w+1)*(h:ℝ)^2*((x:ℝ)-h) := by
  rw [← sum_range_add_sum_Ico _ hx, mul_add]
  apply add_le_add_right
  have hc : (x:ℝ)^2+x*h+(h:ℝ)^2 ≤ (w^2+w+1)*(h:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2,
      mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg h)]
  linarith only [tail_sq_sum hi hx, mul_le_mul_of_nonneg_right hc
    (sub_nonneg.mpr (Nat.cast_le.mpr hx))]

theorem square_upper (p : Nat.Partition n)
    (he : (ofPartition p).colLen 0 = h)
    (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    (hw : ((ofPartition p).rowLen 0 : ℝ) ≤ w * h) (hw' : 0 ≤ w)
    (hs : h * h ≤ n) (ht : (w ^ 2 + w + 1) / 12 + 1 / 6 ≤ U) :
    Tableau.contentSq p ≤ U*(n:ℝ)^2 := by
  let μ := ofPartition p
  have hi (i : ℕ) (hi : i ∈ range h) :=
    row_le_sq_sum (mem_range.mp hi) (hrow i (mem_range.mp hi))
      ((Nat.cast_le.mpr (μ.rowLen_anti 0 i (Nat.zero_le i))).trans hw)
  have hsum : ∑ i ∈ range h, (μ.rowLen i:ℝ) = (n:ℝ) := by
    rw [← Nat.cast_sum, ← YoungAux.card_eq_sum_rowLen μ he.le, card_ofPartition]
  have hr := sum_le_sum hi
  rw [← mul_sum, sum_add_distrib, ← mul_sum, square_sum, ← mul_sum,
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hr
  change ∑ i ∈ range h, ((ofPartition p).rowLen i:ℝ) = (n:ℝ) at hsum
  rw [hsum] at hr
  have ha : (h:ℝ)^4 ≤ (n:ℝ)^2 := by
    rw [show 4 = 2*2 by rfl, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by rw [sq]; exact_mod_cast hs) 2
  rw [Tableau.contentSq, sum_cells (ofPartition p) he.le]
  linarith only [hr, ha, sq_nonneg (h:ℝ), mul_le_mul_of_nonneg_right ht (sq_nonneg (n:ℝ)),
    mul_nonneg (show 0 ≤ w^2+w+1 by positivity) (sq_nonneg ((n:ℝ)-2*(h:ℝ)^2))]

end LiebAll.Cycles.Shape
