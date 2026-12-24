/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Greedy
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentData
import Mathlib.Algebra.Order.Chebyshev

/-! # Exact content-moment tests using row lengths -/

public section

namespace LiebAll.Cycles.Shape

open Finset Lieb

variable {n h w : ℕ}

theorem row_linear (i x : ℕ) :
    2 * (∑ j ∈ range x, ((j:ℝ)-i)) = (x:ℝ)^2 - x - 2*x*i := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem row_quadratic (i x : ℕ) :
    6 * (∑ j ∈ range x, ((j:ℝ)-i)^2) =
      (x:ℝ) * ((x-1)*(2*x-1) - 6*i*(x-1) + 6*(i:ℝ)^2) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem contentSum_cast (p : Nat.Partition n) :
    (contentSum p : ℝ) = ∑ z ∈ (YoungDiagram.ofPartition p).cells, ((z.2:ℝ)-z.1) := by
  simp only [contentSum, Int.cast_sum, Int.cast_sub, Int.cast_natCast]

/-- Twice the first moment and six times the second, on the greedy
profile. Both are integers. -/
@[expose] def totals (n h w : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | i+1 =>
    let t := totals n h w i
    let x := (greedy n h w i : ℤ)
    (t.1 + (x*x - x - 2*x*i), t.2 + x*((x-1)*(2*x-1)-6*i*(x-1)+6*i*i))

theorem totals_linear (n h w y : ℕ) :
    ((totals n h w y).1 : ℝ) =
      2 * (∑ i ∈ range y, ∑ j ∈ range (greedy n h w i), ((j:ℝ)-i)) := by
  induction y with
  | zero => simp [totals]
  | succ y ih =>
    rw [totals, sum_range_succ, mul_add (2:ℝ), row_linear, ← ih]
    push_cast
    ring

theorem totals_quadratic (n h w y : ℕ) :
    ((totals n h w y).2 : ℝ) =
      6 * (∑ i ∈ range y, ∑ j ∈ range (greedy n h w i), ((j:ℝ)-i)^2) := by
  induction y with
  | zero => simp [totals]
  | succ y ih =>
    rw [totals, sum_range_succ, mul_add (6:ℝ), row_quadratic, ← ih]
    push_cast
    ring

theorem moments_upper (p : Nat.Partition n) (hμ : (YoungDiagram.ofPartition p).colLen 0 ≤ h)
    (hs : h * h ≤ n) (hw : n ≤ h * w) (hhw : h ≤ w)
    (hu : ∀ i < h, h ≤ (YoungDiagram.ofPartition p).rowLen i)
    (hwide : (YoungDiagram.ofPartition p).rowLen 0 ≤ w) :
    2 * (contentSum p : ℝ) ≤ (totals n h w h).1 ∧
      6 * Tableau.contentSq p ≤ (totals n h w h).2 := by
  have hc := content_le_greedy (YoungDiagram.ofPartition p)
    (YoungDiagram.card_ofPartition p) hμ hs hw hhw hu hwide
  rw [totals_linear, totals_quadratic, contentSum_cast]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (by norm_num), mul_le_mul_of_nonneg_left (hc 2)
    (by norm_num)⟩
  simpa only [pow_one] using hc 1

theorem moments_lower (p : Nat.Partition n)
    (hμ : (YoungDiagram.ofPartition p).colLen 0 ≤ h) :
    (n:ℝ)^2 - h*h*n ≤ 2*h*(contentSum p : ℝ) := by
  let μ := YoungDiagram.ofPartition p
  let u (i : ℕ) := (μ.rowLen i:ℝ)
  have hu : Antitone u := fun i j h => Nat.cast_le.mpr (μ.rowLen_anti i j h)
  have hie : Monotone (fun j : ℕ => (j:ℝ)) := fun _ _ h => Nat.cast_le.mpr h
  have hs : ∑ i ∈ range h, u i = (n:ℝ) := by
    unfold u
    rw [← Nat.cast_sum, ← YoungAux.card_eq_sum_rowLen μ hμ, YoungDiagram.card_ofPartition]
  have hm := ((hu.antivary hie).antivaryOn (range h)).card_mul_sum_le_sum_mul_sum
  have hsq := sq_sum_le_card_mul_sum_sq (s := range h) (f := u)
  have hj : 2 * (∑ i ∈ range h, (i:ℝ)) = (h:ℝ)^2-h := by
    simpa only [Nat.cast_zero, sub_zero, mul_zero] using row_linear 0 h
  rw [card_range, hs] at hm hsq
  rw [contentSum_cast, sum_cells μ hμ, mul_comm 2, mul_assoc (h:ℝ) 2, mul_sum _ _ (2:ℝ)]
  simp only [row_linear]
  simp only [sum_sub_distrib, mul_assoc (2:ℝ), ← mul_sum]
  unfold u at hm hsq hs
  rw [hs]
  linarith only [hm, hsq, congrArg (fun x : ℝ => (n:ℝ)*x) hj]

end LiebAll.Cycles.Shape
