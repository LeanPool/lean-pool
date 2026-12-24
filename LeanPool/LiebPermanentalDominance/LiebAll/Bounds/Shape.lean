/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.PieriWidthDrop
public import LeanPool.LiebPermanentalDominance.Lieb.Rep.Naruse
import Mathlib.Algebra.Order.Chebyshev

/-!
# Area and content estimates for Young diagrams

The content sum is half the difference of the sums of squared row and column lengths.
Cauchy on rows and the height bound on each column give the lower endpoint for the
mean transposition sum. This works even before peeling.
-/

public section

namespace Lieb.AllOrders
open YoungDiagram Finset
variable {n : ℕ}

theorem area_upper (μ : YoungDiagram) : μ.card ≤ μ.colLen 0 * μ.rowLen 0 := by
  rw [YoungAux.card_eq_sum_rowLen μ le_rfl]
  simpa using sum_le_card_nsmul (range (μ.colLen 0)) μ.rowLen (μ.rowLen 0)
    (fun i _ => μ.rowLen_anti 0 i (Nat.zero_le _))

theorem area_lower (μ : YoungDiagram) (hh : 0 < μ.colLen 0)
    (hrow : ∀ i < μ.colLen 0, μ.colLen 0 ≤ μ.rowLen i) :
    μ.rowLen 0 + μ.colLen 0 * (μ.colLen 0 - 1) ≤ μ.card := by
  have he : μ.colLen 0 = μ.colLen 0 - 1 + 1 := by omega
  conv_rhs => rw [YoungAux.card_eq_sum_rowLen μ he.le, sum_range_succ']
  rw [add_comm (μ.rowLen 0), mul_comm]
  apply Nat.add_le_add_right
  calc
    _ = ∑ _i ∈ range (μ.colLen 0 - 1), μ.colLen 0 := by simp
    _ ≤ _ := sum_le_sum fun i hi => hrow _ (by have := mem_range.mp hi; omega)

theorem square_of_tight_area (μ : YoungDiagram) (hh : 0 < μ.colLen 0)
    (hrow : ∀ i < μ.colLen 0, μ.colLen 0 ≤ μ.rowLen i)
    (he : μ.card = (μ.colLen 0) ^ 2) :
    ∀ i < μ.colLen 0, μ.rowLen i = μ.colLen 0 := by
  have h := area_lower μ hh hrow
  rw [he, sq, Nat.mul_sub, mul_one] at h
  intro i hi
  have hlow := hrow i hi
  have := μ.rowLen_anti 0 i (Nat.zero_le _)
  have hmul : μ.colLen 0 ≤ μ.colLen 0 * μ.colLen 0 := Nat.le_mul_of_pos_left _ hh
  have hplus := Nat.sub_add_cancel hmul
  omega

theorem corner_content_nonneg (μ : YoungDiagram)
    (hrow : ∀ i < μ.colLen 0, μ.colLen 0 ≤ μ.rowLen i) {i : ℕ}
    (hi : IsRemovableRow μ i) : 0 ≤ ((μ.rowLen i - 1 : ℕ) : ℤ) - i := by
  have hp : 0 < μ.rowLen i := Nat.zero_le _ |>.trans_lt hi
  have hlt := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hp)
  have := hrow i hlt
  omega

private theorem twice_index (m : ℕ) :
    2 * (∑ j ∈ range m, (j : ℝ)) = (m : ℝ)^2 - m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private theorem column_index (μ : YoungDiagram) :
    2 * (∑ x ∈ μ.cells, (x.2 : ℝ)) =
      (∑ i ∈ range (μ.colLen 0), (μ.rowLen i : ℝ)^2) - μ.card := by
  rw [sum_finset_product _ (range (μ.colLen 0)) (fun i => range (μ.rowLen i))
    (YoungAux.mem_cells_iff_range μ le_rfl), mul_sum, YoungAux.card_eq_sum_rowLen μ le_rfl,
    Nat.cast_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => twice_index _

theorem twice_content (p : Nat.Partition n) :
    2 * (contentSum p : ℝ) =
      (∑ i ∈ range ((ofPartition p).colLen 0), ((ofPartition p).rowLen i : ℝ)^2) -
      ∑ j ∈ range ((ofPartition p).rowLen 0), ((ofPartition p).colLen j : ℝ)^2 := by
  set μ := ofPartition p
  have ht := column_index μ.transpose
  rw [card_transpose] at ht
  have hs : (∑ x ∈ μ.transpose.cells, (x.2 : ℝ)) = ∑ x ∈ μ.cells, (x.1 : ℝ) := by
    simp [YoungDiagram.transpose, Equiv.finsetCongr_apply]
  rw [hs] at ht
  simp only [colLen_transpose, rowLen_transpose] at ht
  rw [contentSum, Int.cast_sum]
  simp only [Int.cast_sub, Int.cast_natCast, sum_sub_distrib, mul_sub, column_index]
  rw [ht]
  ring

theorem content_lower (p : Nat.Partition n) :
    (n : ℝ)^2 - ((ofPartition p).colLen 0 : ℝ)^2 * n ≤
      2 * ((ofPartition p).colLen 0 : ℝ) * contentSum p := by
  set μ := ofPartition p
  have hsum (ν : YoungDiagram) :
      (∑ i ∈ range (ν.colLen 0), (ν.rowLen i : ℝ)) = ν.card := by
    exact_mod_cast (YoungAux.card_eq_sum_rowLen ν le_rfl).symm
  have hr := sq_sum_le_card_mul_sum_sq (s := range (μ.colLen 0)) (f := fun i => (μ.rowLen i : ℝ))
  rw [hsum, card_range, card_ofPartition] at hr
  have hc : (∑ j ∈ range (μ.rowLen 0), (μ.colLen j : ℝ)^2) ≤ (μ.colLen 0 : ℝ) * n := by
    have ht := hsum μ.transpose
    simp only [colLen_transpose, rowLen_transpose, card_transpose] at ht
    rw [card_ofPartition] at ht
    rw [← ht, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast μ.colLen_anti 0 j (Nat.zero_le _))
      (Nat.cast_nonneg _)
  rw [mul_comm 2, mul_assoc, twice_content]
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (μ.colLen 0))]

end Lieb.AllOrders
