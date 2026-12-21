/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-!
# Two estimates for exterior edges with equal signs

Write `a = t + α` for the size of the sign side, `d = 2 * t + (α + β)`
for the weight cap, and `o` for the size of the opposite exterior class.
The missing counts of the endpoints are encoded by differences `x, y`
and smaller counts `u, v`. The ordered pair cost is `f`.
-/

@[expose] public section

namespace FonDerFlaassV2

private theorem capped_product (x y d F o : ℤ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxd : x ≤ d) (hyd : y ≤ d)
    (hF : 0 ≤ F) (hxf : x ≤ F + 2 * o) (hyf : y ≤ F + 2 * o) :
    x * y ≤ d * F + 2 * min x y * o := by
  by_cases h : x ≤ y
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hyf),
      mul_nonneg (sub_nonneg.mpr hxd) hF]
  · rw [min_eq_right (le_of_not_ge h)]
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr hxf),
      mul_nonneg (sub_nonneg.mpr hyd) hF]

theorem shifted_same_ordinary (t α β x y u v f o : ℤ)
    (ht : 0 ≤ t) (ha : 0 ≤ α) (hb : 0 ≤ β) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (_ho : 0 ≤ o) (hxo : t + α - β - x ≤ o) (hyo : t + α - β - y ≤ o)
    (hf : β + |t + α - x - y| ≤ f + 2 * (u + v)) :
    let d := 2 * t + (α + β)
    let X := min (2 * x) d
    let Y := min (2 * y) d
    X * Y ≤ 2 * d * (f + 2 * (u + v)) + 2 * min X Y * o := by
  intro d X Y
  have h1 := neg_le_abs (t + α - x - y)
  have h2 := abs_nonneg (t + α - x - y)
  rw [mul_assoc, mul_left_comm (2 : ℤ) d]
  dsimp only [X, Y, d]
  apply capped_product <;> omega

-- If the endpoints are capped by d, excess of the sum above 2b costs
-- at most d per unit in the product.
private theorem product_above_midpoint (X Y d b z : ℤ)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hxd : X ≤ d) (hyd : Y ≤ d)
    (hb : 0 ≤ b) (_hbd : b ≤ d) (hz : 0 ≤ z) (hs : X + Y ≤ 2 * b + z) :
    X * Y ≤ b ^ 2 + d * z := by
  by_cases h : X + Y ≤ 2 * b
  · have h1 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * b + X + Y by omega)
    have h2 := mul_nonneg (show 0 ≤ d by omega) hz
    nlinarith only [h1, h2, sq_nonneg (X - Y)]
  · have h1 := mul_nonneg (show 0 ≤ X + Y - 2 * b by omega)
      (show 0 ≤ 4 * d - (X + Y + 2 * b) by omega)
    have h2 := mul_nonneg (show 0 ≤ d by omega) (sub_nonneg.mpr hs)
    nlinarith only [h1, h2, sq_nonneg (X - Y)]

private theorem raised_product (X Y d a b m o F : ℤ)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (had : a ≤ d) (ha : 0 ≤ a)
    (hx : m ≤ X) (hy : m ≤ Y) (hhigh : a - b ≤ m)
    (hsel : 2 * a - 2 * b - m ≤ 2 * o) (hF : 2 * b ≤ F) (hs : X + Y - 2 * a + 2 * b ≤ F) :
    min X d * min Y d ≤ d * F + 2 * min m d * o := by
  by_cases hmd : m ≤ d
  · rw [min_eq_left hmd]
    have hpay := mul_nonneg hm (sub_nonneg.mpr hsel)
    by_cases hma : m ≤ a
    · have hprod := product_above_midpoint (min X d) (min Y d) d a (F - 2 * b)
        (by omega) (by omega) (by omega) (by omega) ha had (by omega) (by omega)
      have haux := mul_nonneg (show 0 ≤ a - m by omega) (show 0 ≤ b - (a - m) by omega)
      have haux' := mul_nonneg hb (show 0 ≤ 2 * (d - m) - (a - m) by omega)
      nlinarith only [hprod, haux, haux', hpay]
    · have hprod := product_above_midpoint (min X d) (min Y d) d m (F - 2 * b - 2 * (m - a))
        (by omega) (by omega) (by omega) (by omega) hm hmd (by omega) (by omega)
      have haux := mul_nonneg (show 0 ≤ d - m by omega) (show 0 ≤ m - a + b by omega)
      nlinarith only [hprod, haux, hpay]
  · rw [min_eq_right (show d ≤ X by omega), min_eq_right (show d ≤ Y by omega),
      min_eq_right (show d ≤ m by omega)]
    have haux := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ F + 2 * o - d by omega)
    nlinarith only [haux]

theorem shifted_same_high (t α β x y u v f o : ℤ)
    (ht : 0 ≤ t) (ha : 0 ≤ α) (hb : 0 ≤ β) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (_ho : 0 ≤ o) (hu : 0 ≤ u) (hv : 0 ≤ v) (hxo : t + α - β - x ≤ o) (hyo : t + α - β - y ≤ o)
    (hxh : t + α - β - x ≤ x) (hyh : t + α - β - y ≤ y)
    (hf : 2 * β + |2 * (t + α) - (2 * x + u) - (2 * y + v)| ≤ 2 * f + 3 * (u + v)) :
    let d := 2 * t + (α + β)
    min (2 * x + u) d * min (2 * y + v) d ≤
      d * (2 * f + 3 * (u + v)) + 2 * min (min (2 * x) (2 * y)) d * o := by
  have h1 := neg_le_abs (2 * (t + α) - (2 * x + u) - (2 * y + v))
  have h2 := abs_nonneg (2 * (t + α) - (2 * x + u) - (2 * y + v))
  exact raised_product (2 * x + u) (2 * y + v) (2 * t + (α + β)) (t + α) β (min (2 * x) (2 * y)) o
    (2 * f + 3 * (u + v)) hb (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

end FonDerFlaassV2
