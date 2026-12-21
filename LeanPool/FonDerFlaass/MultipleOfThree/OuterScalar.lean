/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-! # Outer Scalar -/

@[expose] public section

namespace Fdf

/-- The smaller of twice the imbalance and the vertex weight cap. -/
def outerWeight (n r s : ℤ) : ℤ := min (2 * s) (2 * n + r)

theorem outerWeight_nonneg (n r s : ℤ) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hs : 0 ≤ s) : 0 ≤ outerWeight n r s := by
  unfold outerWeight
  exact le_min (by omega) (by omega)

theorem outerWeight_le_cap (n r s : ℤ) : outerWeight n r s ≤ 2 * n + r :=
  min_le_right _ _

theorem outerWeight_le_size (n r s : ℤ) : outerWeight n r s ≤ 2 * s :=
  min_le_left _ _

theorem outer_point_lo (s δ β k : ℤ) (hs : 0 ≤ s) (hd : k ≤ δ - β) :
    s * k ≤ s * (δ - β) := mul_le_mul_of_nonneg_left hd hs

theorem outer_point_hi (n r s δ β : ℤ) (hd : β ≤ δ) :
    outerWeight n r s * (δ - β) ≤ 2 * s * (δ - β) :=
  mul_le_mul_of_nonneg_right (outerWeight_le_size _ _ _) (by omega)

theorem outer_cross_lo (n r s u : ℤ) (hu : u ≤ n + r) :
    -s ≤ n + r - s - u := by omega

theorem outer_cross_hi (n r s u : ℤ) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hs : s ≤ n + r) (hu : u ≤ n + r) (hsu : s + u ≤ 2 * n + r) :
    0 ≤ 2 * (2 * n + r) * (n + r - s - u) +
      outerWeight n r s * outerWeight n r u := by
  unfold outerWeight
  have hd : 0 ≤ 2 * n + r := by omega
  by_cases h1 : 2 * s ≤ 2 * n + r <;> by_cases h2 : 2 * u ≤ 2 * n + r
  · rw [min_eq_left h1, min_eq_left h2]
    have hp := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    have hq := mul_nonneg hd hr
    nlinarith only [hp, hq]
  · rw [min_eq_left h1, min_eq_right (by omega : 2 * n + r ≤ 2 * u)]
    have hp := mul_nonneg hd (show 0 ≤ n + r - u by omega)
    nlinarith only [hp]
  · rw [min_eq_right (by omega : 2 * n + r ≤ 2 * s), min_eq_left h2]
    have hp := mul_nonneg hd (show 0 ≤ n + r - s by omega)
    nlinarith only [hp]
  · rw [min_eq_right (by omega : 2 * n + r ≤ 2 * s),
      min_eq_right (by omega : 2 * n + r ≤ 2 * u)]
    have hp := mul_nonneg hd (show 0 ≤ 2 * n + r - (s + u) by omega)
    have hq := mul_nonneg hd hr
    nlinarith only [hp, hq]

theorem outer_same_aux (x s u β k : ℤ)
    (hs : x - s - β ≤ k) (hu : x - u - β ≤ k) :
    min s u ≤ β+|x - s - u|+k := by
  by_cases h : s ≤ u
  · rw [min_eq_left h]
    have hh := neg_abs_le (x - s - u)
    omega
  · rw [min_eq_right (by omega : u ≤ s)]
    have hh := neg_abs_le (x - s - u)
    omega

theorem outer_same_hi (n r x s u β k : ℤ)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hs0 : 0 ≤ s) (hu0 : 0 ≤ u)
    (hs : x - s - β ≤ k) (hu : x - u - β ≤ k) :
    outerWeight n r s * outerWeight n r u ≤
      2 * (2 * n + r) * (β+|x - s - u|+k) := by
  have hd : 0 ≤ 2 * n + r := by omega
  have hm := outer_same_aux x s u β k hs hu
  by_cases h : s ≤ u
  · rw [min_eq_left h] at hm
    calc
      outerWeight n r s * outerWeight n r u ≤ 2 * s * (2 * n + r) :=
        mul_le_mul (outerWeight_le_size _ _ _) (outerWeight_le_cap _ _ _)
          (outerWeight_nonneg _ _ _ hn hr hu0) (by omega)
      _ ≤ 2 * (2 * n + r) * (β+|x - s - u|+k) := by
        have hp := mul_le_mul_of_nonneg_left hm hd
        nlinarith only [hp]
  · rw [min_eq_right (by omega : u ≤ s)] at hm
    calc
      outerWeight n r s * outerWeight n r u ≤ (2 * n + r) * (2 * u) :=
        mul_le_mul (outerWeight_le_cap _ _ _) (outerWeight_le_size _ _ _)
          (outerWeight_nonneg _ _ _ hn hr hu0) hd
      _ ≤ 2 * (2 * n + r) * (β+|x - s - u|+k) := by
        have hp := mul_le_mul_of_nonneg_left hm hd
        nlinarith only [hp]

theorem outer_same_edge (n r x s u diff β : ℤ)
    (hxs : x + β = n + r)
    (h1 : diff ≤ s + u) (h2 : diff ≤ 2 * x - s - u) :
    β+|x - s - u| ≤ n + r - diff := by
  by_cases h : 0 ≤ x - s - u
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_neg (by omega : x - s - u < 0)]
    omega

theorem outer_point_exact (n α β a b : ℤ) (h : b ≤ a) :
    (n + α - β) * a + (n - α + β) * b - (a - b) ^ 2 =
      (a - b) * (n + α - (a - b) - β) + 2 * n * min a b := by
  rw [min_eq_right h]
  ring

end Fdf
