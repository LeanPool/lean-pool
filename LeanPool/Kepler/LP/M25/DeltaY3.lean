/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpGeoIneq106

/-!
# Delta Y3

Kepler.Text.LP.M25.DeltaY3 — `deltaY` positivity on `[2,2.52]^5 × {3}`
  (lane `hlp-m25-faceonly-w1`, PLAN-3FAM §4).

  This is the `y4 = 3` companion of `deltaY_pos_of_Icc_252`
  (`LpGeoIneq106.lean:40`), needed by the `ineq104` fan-guard supply to lift
  the `LpIneqs` statement 077 (box `y4 = 3`) to `y4' ≥ 3` via
  `dih_y_mono_p22` (`LocalAuto22.lean:5136`).

  Numeric anchor: `deltaX x1 x2 x3 9 x5 x6` on `[4,6.3504]^5` has corner
  minimum 18.56348928 > 0; it is concave in each variable (square-term
  coefficient `-x4 = -9 < 0`), so the corner check is complete.

  Trust: no axiom / sorry / admit / native_decide.
-/

@[expose] public section

namespace Kepler.Text.LP.M25

open Kepler.Text

private theorem concave_quad_pos {a b c lo hi x : ℝ}
    (ha : a ≤ 0) (hx : lo ≤ x ∧ x ≤ hi)
    (hlo : 0 < a * lo ^ 2 + b * lo + c) (hhi : 0 < a * hi ^ 2 + b * hi + c) :
    0 < a * x ^ 2 + b * x + c := by
  have h1 : 0 ≤ (x - lo) * (hi - x) := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have h2 : 0 ≤ hi - lo := by linarith
  by_cases hxl : x = lo
  · rw [hxl]; exact hlo
  · have hcomb : (hi - lo) * (a * x ^ 2 + b * x + c) =
        (hi - x) * (a * lo ^ 2 + b * lo + c) + (x - lo) * (a * hi ^ 2 + b * hi + c) +
        (-a) * (hi - lo) * ((x - lo) * (hi - x)) := by ring
    have hpos_rhs : 0 < (hi - x) * (a * lo ^ 2 + b * lo + c) + (x - lo) * (a * hi ^ 2 + b * hi + c)
      +
        (-a) * (hi - lo) * ((x - lo) * (hi - x)) := by
      have ha' : 0 ≤ (-a) * (hi - lo) * ((x - lo) * (hi - x)) :=
        mul_nonneg (mul_nonneg (by linarith) h2) h1
      have ht1 : 0 ≤ (hi - x) * (a * lo ^ 2 + b * lo + c) := mul_nonneg (by linarith) (le_of_lt hlo)
      have hgt : 0 < (x - lo) * (a * hi ^ 2 + b * hi + c) :=
        mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxl))) hhi
      linarith
    nlinarith

/-- `deltaY y1 y2 y3 3 y5 y6 > 0` on the `[2, 2.52]^5` box. -/
theorem deltaY_pos_of_Icc_3 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < deltaY y1 y2 y3 3 y5 y6 := by
  unfold deltaY
  norm_num only
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1 : 4 ≤ x1 ∧ x1 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : 4 ≤ x2 ∧ x2 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : 4 ≤ x3 ∧ x3 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : 4 ≤ x5 ∧ x5 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : 4 ≤ x6 ∧ x6 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hstep1 : ∀ a1 a2 a3 a5 a6 : ℝ,
      (a1 = 4 ∨ a1 = 6.3504) → (a2 = 4 ∨ a2 = 6.3504) → (a3 = 4 ∨ a3 = 6.3504) →
      (a5 = 4 ∨ a5 = 6.3504) → (a6 = 4 ∨ a6 = 6.3504) →
      0 < deltaX a1 a2 a3 9 a5 a6 := by
    intro a1 a2 a3 a5 a6 h1' h2' h3' h5' h6'
    rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;>
      rcases h3' with rfl | rfl <;> rcases h5' with rfl | rfl <;>
      rcases h6' with rfl | rfl <;> (unfold deltaX; norm_num)
  have hstep2 : ∀ a1 a2 a3 a5 : ℝ,
      (a1 = 4 ∨ a1 = 6.3504) → (a2 = 4 ∨ a2 = 6.3504) → (a3 = 4 ∨ a3 = 6.3504) →
      (a5 = 4 ∨ a5 = 6.3504) → 0 < deltaX a1 a2 a3 9 a5 x6 := by
    intro a1 a2 a3 a5 h1' h2' h3' h5'
    have hpoly : ∀ z : ℝ, deltaX a1 a2 a3 9 a5 z =
        (-a3) * z ^ 2 + (a3 * (a1 + a2 - a3 + 9 + a5) + a1 * 9 + a2 * a5 - a1 * a2 - 9 * a5) * z +
        (a1 * 9 * (-a1 + a2 + a3 - 9 + a5) + a2 * a5 * (a1 - a2 + a3 + 9 - a5) - a2 * a3 * 9 - a1 *
          a3 * a5) :=
      fun z => by unfold deltaX; ring
    rw [hpoly]
    refine concave_quad_pos (by rcases h3' with rfl | rfl <;> norm_num) hx6 ?_ ?_
    · rw [← hpoly]; exact hstep1 a1 a2 a3 a5 4 h1' h2' h3' h5' (Or.inl rfl)
    · rw [← hpoly]; exact hstep1 a1 a2 a3 a5 6.3504 h1' h2' h3' h5' (Or.inr rfl)
  have hstep3 : ∀ a1 a2 a3 : ℝ,
      (a1 = 4 ∨ a1 = 6.3504) → (a2 = 4 ∨ a2 = 6.3504) → (a3 = 4 ∨ a3 = 6.3504) →
      0 < deltaX a1 a2 a3 9 x5 x6 := by
    intro a1 a2 a3 h1' h2' h3'
    have hpoly : ∀ z : ℝ, deltaX a1 a2 a3 9 z x6 =
        (-a2) * z ^ 2 + (a2 * (a1 - a2 + a3 + 9 + x6) + a1 * 9 + a3 * x6 - a1 * a3 - 9 * x6) * z +
        (a1 * 9 * (-a1 + a2 + a3 - 9 + x6) + a3 * x6 * (a1 + a2 - a3 + 9 - x6) - a2 * a3 * 9 - a1 *
          a2 * x6) :=
      fun z => by unfold deltaX; ring
    rw [hpoly]
    refine concave_quad_pos (by rcases h2' with rfl | rfl <;> norm_num) hx5 ?_ ?_
    · rw [← hpoly]; exact hstep2 a1 a2 a3 4 h1' h2' h3' (Or.inl rfl)
    · rw [← hpoly]; exact hstep2 a1 a2 a3 6.3504 h1' h2' h3' (Or.inr rfl)
  have hstep4 : ∀ a1 a2 : ℝ,
      (a1 = 4 ∨ a1 = 6.3504) → (a2 = 4 ∨ a2 = 6.3504) →
      0 < deltaX a1 a2 x3 9 x5 x6 := by
    intro a1 a2 h1' h2'
    have hpoly : ∀ z : ℝ, deltaX a1 a2 z 9 x5 x6 =
        (-x6) * z ^ 2 + (x6 * (a1 + a2 + 9 + x5 - x6) + a1 * 9 + a2 * x5 - a2 * 9 - a1 * x5) * z +
        (a1 * 9 * (-a1 + a2 - 9 + x5 + x6) + a2 * x5 * (a1 - a2 + 9 - x5 + x6) - a1 * a2 * x6 - 9 *
          x5 * x6) :=
      fun z => by unfold deltaX; ring
    rw [hpoly]
    refine concave_quad_pos (by linarith) hx3 ?_ ?_
    · rw [← hpoly]; exact hstep3 a1 a2 4 h1' h2' (Or.inl rfl)
    · rw [← hpoly]; exact hstep3 a1 a2 6.3504 h1' h2' (Or.inr rfl)
  have hstep5 : ∀ a1 : ℝ, (a1 = 4 ∨ a1 = 6.3504) → 0 < deltaX a1 x2 x3 9 x5 x6 := by
    intro a1 h1'
    have hpoly : ∀ z : ℝ, deltaX a1 z x3 9 x5 x6 =
        (-x5) * z ^ 2 + (x5 * (a1 + x3 + 9 - x5 + x6) + a1 * 9 + x3 * x6 - x3 * 9 - a1 * x6) * z +
        (a1 * 9 * (-a1 + x3 - 9 + x5 + x6) + x3 * x6 * (a1 - x3 + 9 + x5 - x6) - a1 * x3 * x5 - 9 *
          x5 * x6) :=
      fun z => by unfold deltaX; ring
    rw [hpoly]
    refine concave_quad_pos (by linarith) hx2 ?_ ?_
    · rw [← hpoly]; exact hstep4 a1 4 h1' (Or.inl rfl)
    · rw [← hpoly]; exact hstep4 a1 6.3504 h1' (Or.inr rfl)
  have hpoly : ∀ z : ℝ, deltaX z x2 x3 9 x5 x6 =
      (-9) * z ^ 2 + (9 * (x2 + x3 - 9 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * z +
      (x2 * x5 * (-x2 + x3 + 9 - x5 + x6) + x3 * x6 * (x2 - x3 + 9 + x5 - x6) - x2 * x3 * 9 - 9 * x5
        * x6) :=
    fun z => by unfold deltaX; ring
  rw [hpoly]
  refine concave_quad_pos (by norm_num) hx1 ?_ ?_
  · rw [← hpoly]; exact hstep5 4 (Or.inl rfl)
  · rw [← hpoly]; exact hstep5 6.3504 (Or.inr rfl)


end Kepler.Text.LP.M25
