/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Moments

/-! # Row and column sums for the uniform shape bounds -/

public section

namespace LiebAll.Cycles.Shape

open Finset Lieb YoungDiagram

variable {n h : ℕ} {w : ℝ}

/-- The sum of squared row lengths, obtained by counting each row length once at each of its cells. -/
@[expose] noncomputable def rowArea (μ : YoungDiagram) : ℝ :=
  ∑ x ∈ μ.cells, (μ.rowLen x.1 : ℝ)

theorem rowArea_eq (μ : YoungDiagram) (he : μ.colLen 0 ≤ h) :
    rowArea μ = ∑ i ∈ range h, (μ.rowLen i : ℝ)^2 := by
  rw [rowArea, sum_cells μ he]
  simp [sq]

theorem rowArea_coord (μ : YoungDiagram) :
    rowArea μ = ∑ x ∈ μ.cells, (2*(x.2:ℝ)+1) := by
  rw [rowArea_eq μ le_rfl, sum_cells μ le_rfl]
  apply sum_congr rfl
  intro i _
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hr := row_linear 0 (μ.rowLen i)
  simp only [Nat.cast_zero, sub_zero, mul_zero] at hr
  linarith only [hr]

theorem columnArea_eq (μ : YoungDiagram) :
    rowArea μ.transpose = ∑ x ∈ μ.cells, (μ.colLen x.2:ℝ) := by
  rw [rowArea]
  simp [transpose, Equiv.finsetCongr_apply, sum_map, ← rowLen_transpose]

theorem columnArea_coord (μ : YoungDiagram) :
    rowArea μ.transpose = ∑ x ∈ μ.cells, (2*(x.1:ℝ)+1) := by
  rw [rowArea_coord]
  simp [transpose, Equiv.finsetCongr_apply, sum_map]

theorem contentSum_area (p : Nat.Partition n) :
    2*(contentSum p : ℝ) =
      rowArea (ofPartition p) - rowArea (ofPartition p).transpose := by
  rw [contentSum_cast, rowArea_coord, columnArea_coord, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem hookLength_area (μ : YoungDiagram) :
    2 * (∑ x ∈ μ.cells, (hookLength μ x : ℝ)) = rowArea μ + rowArea μ.transpose := by
  have he : 2 * (∑ x ∈ μ.cells, (hookLength μ x : ℝ)) =
      2 * (rowArea μ + rowArea μ.transpose) - (rowArea μ + rowArea μ.transpose) := by
    conv => rhs; lhs; rhs; rw [columnArea_eq, rowArea]
    conv => rhs; rhs; rw [columnArea_coord, rowArea_coord]
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    have h₁ := μ.mem_iff_lt_rowLen.mp hx
    have h₂ := μ.mem_iff_lt_colLen.mp hx
    rw [hookLength, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub h₁.le,
      Nat.cast_sub h₂.le, Nat.cast_one]
    ring
  linarith only [he]

theorem rowArea_le (μ : YoungDiagram) (hn : μ.card = n) (he : μ.colLen 0 = h)
    (hrow : ∀ i < h, h ≤ μ.rowLen i) (hw : (μ.rowLen 0 : ℝ) ≤ w * h) :
    rowArea μ ≤ (w+1)*h*n - w*(h:ℝ)^3 := by
  have hsum : ∑ i ∈ range h, (μ.rowLen i:ℝ) = (n:ℝ) := by
    rw [← Nat.cast_sum, ← YoungAux.card_eq_sum_rowLen μ he.le, hn]
  rw [rowArea_eq μ he.le]
  have hi (i : ℕ) (hi : i ∈ range h) :
      (μ.rowLen i:ℝ)^2 ≤ (w+1)*h*(μ.rowLen i:ℝ) - w*(h:ℝ)^2 := by
    have h₁ : (h:ℝ) ≤ μ.rowLen i := Nat.cast_le.mpr (hrow i (mem_range.mp hi))
    have h₂ := (Nat.cast_le.mpr (μ.rowLen_anti 0 i (Nat.zero_le i))).trans hw
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  apply (sum_le_sum hi).trans_eq
  rw [sum_sub_distrib, ← mul_sum, hsum, sum_const, card_range, nsmul_eq_mul]
  ring

theorem columnArea_lower (μ : YoungDiagram) (he : μ.colLen 0 = h)
    (hrow : ∀ i < h, h ≤ μ.rowLen i) : (h:ℝ)^3 ≤ rowArea μ.transpose := by
  rw [columnArea_coord, sum_cells μ he.le]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have ht : ∑ i ∈ range h, (h:ℝ)*(2*(i:ℝ)+1) = (h:ℝ)^3 := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have hr := row_linear 0 h
    simp only [Nat.cast_zero, sub_zero, mul_zero] at hr
    rw [hr]
    ring
  rw [← ht]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hrow i (mem_range.mp hi))) (by positivity)

theorem columnArea_upper (μ : YoungDiagram) (hn : μ.card = n) (he : μ.colLen 0 = h) :
    rowArea μ.transpose ≤ h*(n:ℝ) := by
  rw [columnArea_eq]
  apply le_trans (sum_le_sum (g := fun _ => (h:ℝ))
    fun x _ => Nat.cast_le.mpr ((μ.colLen_anti 0 x.2 (Nat.zero_le _)).trans_eq he))
  rw [sum_const, nsmul_eq_mul, show μ.cells.card = n from hn, mul_comm]

end LiebAll.Cycles.Shape
