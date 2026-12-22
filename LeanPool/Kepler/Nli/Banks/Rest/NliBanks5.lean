/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: NliBanks5, NliBanks6, NliBanks7
module

public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks3

/-!
Kepler.NliBanks5 — W3 lane `nli-unknown-w3`, tasks 1–2.

Two `rad2` banks whose `y3`-slot is subcritical (`x3` down to `4`, not `5.76`):
* `nliRestMKFKQWUhalfwt`
* `nliRestZTGIJCF4_0_1_1_1` (`ZTGIJCF4 0 1 1 1`)
-/

@[expose] public section

/-! ### Section: `NliBanks5` -/
section
namespace Kepler.NliBanks5
open Kepler.Text
open Kepler.NliBanks3
open Kepler.NliHminus

/-! ## Wide axis monotonicity (`x3 ≥ 4` instead of `5.76`) -/

private theorem HW_mono_step {Ha Hb a b lo : ℝ} (G A : ℝ)
    (hlo : lo ≤ a) (hb : a ≤ b) (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hid : Hb - Ha = (b - a) * (G + A * (a + b - 2 * lo))) :
    Ha ≤ Hb :=
  sub_nonneg.mp (hid ▸ mul_nonneg (sub_nonneg.mpr hb)
    (add_nonneg hG (mul_nonneg hA (by linarith))))

theorem HW_1 (a b x2 x3 x4 x5 x6 : ℝ)
    (ha : (6.0650528 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (8 : ℝ))
    (h2 : (4 : ℝ) ≤ x2) (_h2h : x2 ≤ 8) (h3 : (4 : ℝ) ≤ x3) (_h3h : x3 ≤ 8)
    (h4 : (4 : ℝ) ≤ x4) (h4h : x4 ≤ 8) (h5 : (4 : ℝ) ≤ x5) (_h5h : x5 ≤ 8)
    (h6 : (4 : ℝ) ≤ x6) (_h6h : x6 ≤ 8) :
    rhoX a x2 x3 x4 x5 x6 - 8 * deltaX a x2 x3 x4 x5 x6 ≤
      rhoX b x2 x3 x4 x5 x6 - 8 * deltaX b x2 x3 x4 x5 x6 := by
  have gx2 : (0 : ℝ) ≤ x2 - 4 := sub_nonneg.mpr h2
  have gx3 : (0 : ℝ) ≤ x3 - 4 := sub_nonneg.mpr h3
  have gx4 : (0 : ℝ) ≤ x4 - 4 := sub_nonneg.mpr h4
  have gx5 : (0 : ℝ) ≤ x5 - 4 := sub_nonneg.mpr h5
  have gx6 : (0 : ℝ) ≤ x6 - 4 := sub_nonneg.mpr h6
  have gv : (0 : ℝ) ≤ 8 - x4 := sub_nonneg.mpr h4h
  refine HW_mono_step
    (16.5204224 * (8 - x4) + 4.1301056 * (x4 - 4) * (8 - x4)
      + 8 * (x3 - 4) * (x5 - 4) + 8 * (x2 - 4) * (x6 - 4)
      + 2 * (x3 - 4) * (x4 - 4) * (x6 - 4)
      + 2 * (x2 - 4) * (x4 - 4) * (x5 - 4))
    (x4 * (8 - x4)) ha hb (by positivity) (mul_nonneg (by linarith) gv) ?_
  unfold rhoX deltaX; ring

theorem HW_2 (a b x1 x3 x4 x5 x6 : ℝ)
    (ha : (4 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (8 : ℝ))
    (h1 : (6.0650528 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064)
    (h3 : (4 : ℝ) ≤ x3) (_h3h : x3 ≤ 8) (h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8)
    (h5 : (4 : ℝ) ≤ x5) (h5h : x5 ≤ 8) (h6 : (4 : ℝ) ≤ x6) (_h6h : x6 ≤ 8) :
    rhoX x1 a x3 x4 x5 x6 - 8 * deltaX x1 a x3 x4 x5 x6 ≤
      rhoX x1 b x3 x4 x5 x6 - 8 * deltaX x1 b x3 x4 x5 x6 := by
  have gx1 : (0 : ℝ) ≤ x1 - 6.0650528 := sub_nonneg.mpr h1
  have gx3 : (0 : ℝ) ≤ x3 - 4 := sub_nonneg.mpr h3
  have gx4 : (0 : ℝ) ≤ x4 - 4 := sub_nonneg.mpr h4
  have gx5 : (0 : ℝ) ≤ x5 - 4 := sub_nonneg.mpr h5
  have gx6 : (0 : ℝ) ≤ x6 - 4 := sub_nonneg.mpr h6
  refine HW_mono_step
    (16.5204224 * (x6 - 4) + 4.1301056 * (x4 - 4) * (x5 - 4)
      + 8 * (x3 - 4) * (x4 - 4) + 8 * (x1 - 6.0650528) * (x6 - 4)
      + 2 * (x3 - 4) * (x5 - 4) * (x6 - 4)
      + 2 * (x1 - 6.0650528) * (x4 - 4) * (x5 - 4))
    (x5 * (8 - x5)) ha hb (by positivity) (mul_nonneg (by linarith) (sub_nonneg.mpr h5h)) ?_
  unfold rhoX deltaX; ring

theorem HW_3 (a b x1 x2 x4 x5 x6 : ℝ)
    (ha : (4 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (8 : ℝ))
    (h1 : (6.0650528 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064)
    (h2 : (4 : ℝ) ≤ x2) (_h2h : x2 ≤ 8) (h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8)
    (h5 : (4 : ℝ) ≤ x5) (_h5h : x5 ≤ 8) (h6 : (4 : ℝ) ≤ x6) (h6h : x6 ≤ 8) :
    rhoX x1 x2 a x4 x5 x6 - 8 * deltaX x1 x2 a x4 x5 x6 ≤
      rhoX x1 x2 b x4 x5 x6 - 8 * deltaX x1 x2 b x4 x5 x6 := by
  have gx1 : (0 : ℝ) ≤ x1 - 6.0650528 := sub_nonneg.mpr h1
  have gx2 : (0 : ℝ) ≤ x2 - 4 := sub_nonneg.mpr h2
  have gx4 : (0 : ℝ) ≤ x4 - 4 := sub_nonneg.mpr h4
  have gx5 : (0 : ℝ) ≤ x5 - 4 := sub_nonneg.mpr h5
  have gx6 : (0 : ℝ) ≤ x6 - 4 := sub_nonneg.mpr h6
  refine HW_mono_step
    (16.5204224 * (x5 - 4) + 4.1301056 * (x4 - 4) * (x6 - 4)
      + 8 * (x2 - 4) * (x4 - 4) + 8 * (x1 - 6.0650528) * (x5 - 4)
      + 2 * (x2 - 4) * (x5 - 4) * (x6 - 4)
      + 2 * (x1 - 6.0650528) * (x4 - 4) * (x6 - 4))
    (x6 * (8 - x6)) ha hb (by positivity) (mul_nonneg (by linarith) (sub_nonneg.mpr h6h)) ?_
  unfold rhoX deltaX; ring

theorem HW_4 (a b x1 x2 x3 x5 x6 : ℝ)
    (ha : (4 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (8 : ℝ))
    (h1 : (6.0650528 : ℝ) ≤ x1) (h1h : x1 ≤ 7.02674064)
    (h2 : (4 : ℝ) ≤ x2) (_h2h : x2 ≤ 8) (h3 : (4 : ℝ) ≤ x3) (_h3h : x3 ≤ 8)
    (h5 : (4 : ℝ) ≤ x5) (_h5h : x5 ≤ 8) (h6 : (4 : ℝ) ≤ x6) (_h6h : x6 ≤ 8) :
    rhoX x1 x2 x3 a x5 x6 - 8 * deltaX x1 x2 x3 a x5 x6 ≤
      rhoX x1 x2 x3 b x5 x6 - 8 * deltaX x1 x2 x3 b x5 x6 := by
  have gx1 : (0 : ℝ) ≤ x1 - 6.0650528 := sub_nonneg.mpr h1
  have gx2 : (0 : ℝ) ≤ x2 - 4 := sub_nonneg.mpr h2
  have gx3 : (0 : ℝ) ≤ x3 - 4 := sub_nonneg.mpr h3
  have gx5 : (0 : ℝ) ≤ x5 - 4 := sub_nonneg.mpr h5
  have gx6 : (0 : ℝ) ≤ x6 - 4 := sub_nonneg.mpr h6
  refine HW_mono_step
    (8 * (x5 - 4) * (x6 - 4) + 4.1301056 * (x3 - 4) * (x6 - 4)
      + 4.1301056 * (x2 - 4) * (x5 - 4) + 8 * (x2 - 4) * (x3 - 4)
      + 2 * (x1 - 6.0650528) * (x3 - 4) * (x6 - 4)
      + 2 * (x1 - 6.0650528) * (x2 - 4) * (x5 - 4))
    (x1 * (8 - x1)) ha hb (by positivity) (mul_nonneg (by linarith) (by linarith)) ?_
  unfold rhoX deltaX; ring

theorem HW_5 (a b x1 x2 x3 x4 x6 : ℝ)
    (ha : (4 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (8 : ℝ))
    (h1 : (6.0650528 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064)
    (h2 : (4 : ℝ) ≤ x2) (h2h : x2 ≤ 8) (h3 : (4 : ℝ) ≤ x3) (_h3h : x3 ≤ 8)
    (h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8) (h6 : (4 : ℝ) ≤ x6) (_h6h : x6 ≤ 8) :
    rhoX x1 x2 x3 x4 a x6 - 8 * deltaX x1 x2 x3 x4 a x6 ≤
      rhoX x1 x2 x3 x4 b x6 - 8 * deltaX x1 x2 x3 x4 b x6 := by
  have gx1 : (0 : ℝ) ≤ x1 - 6.0650528 := sub_nonneg.mpr h1
  have gx2 : (0 : ℝ) ≤ x2 - 4 := sub_nonneg.mpr h2
  have gx3 : (0 : ℝ) ≤ x3 - 4 := sub_nonneg.mpr h3
  have gx4 : (0 : ℝ) ≤ x4 - 4 := sub_nonneg.mpr h4
  have gx6 : (0 : ℝ) ≤ x6 - 4 := sub_nonneg.mpr h6
  refine HW_mono_step
    (16.5204224 * (x3 - 4) + 8 * (x4 - 4) * (x6 - 4)
      + 4.1301056 * (x2 - 4) * (x4 - 4) + 8 * (x1 - 6.0650528) * (x3 - 4)
      + 2 * (x2 - 4) * (x3 - 4) * (x6 - 4)
      + 2 * (x1 - 6.0650528) * (x2 - 4) * (x4 - 4))
    (x2 * (8 - x2)) ha hb (by positivity) (mul_nonneg (by linarith) (sub_nonneg.mpr h2h)) ?_
  unfold rhoX deltaX; ring

theorem HW_6 (a b x1 x2 x3 x4 x5 : ℝ)
    (ha : (4 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (8 : ℝ))
    (h1 : (6.0650528 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064)
    (h2 : (4 : ℝ) ≤ x2) (_h2h : x2 ≤ 8) (h3 : (4 : ℝ) ≤ x3) (h3h : x3 ≤ 8)
    (h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8) (h5 : (4 : ℝ) ≤ x5) (_h5h : x5 ≤ 8) :
    rhoX x1 x2 x3 x4 x5 a - 8 * deltaX x1 x2 x3 x4 x5 a ≤
      rhoX x1 x2 x3 x4 x5 b - 8 * deltaX x1 x2 x3 x4 x5 b := by
  have gx1 : (0 : ℝ) ≤ x1 - 6.0650528 := sub_nonneg.mpr h1
  have gx2 : (0 : ℝ) ≤ x2 - 4 := sub_nonneg.mpr h2
  have gx3 : (0 : ℝ) ≤ x3 - 4 := sub_nonneg.mpr h3
  have gx4 : (0 : ℝ) ≤ x4 - 4 := sub_nonneg.mpr h4
  have gx5 : (0 : ℝ) ≤ x5 - 4 := sub_nonneg.mpr h5
  refine HW_mono_step
    (16.5204224 * (x2 - 4) + 8 * (x4 - 4) * (x5 - 4)
      + 4.1301056 * (x3 - 4) * (x4 - 4) + 8 * (x1 - 6.0650528) * (x2 - 4)
      + 2 * (x2 - 4) * (x3 - 4) * (x5 - 4)
      + 2 * (x1 - 6.0650528) * (x3 - 4) * (x4 - 4))
    (x3 * (8 - x3)) ha hb (by positivity) (mul_nonneg (by linarith) (sub_nonneg.mpr h3h)) ?_
  unfold rhoX deltaX; ring

private def deltaXZ_w (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

private theorem deltaXZ_w_cast_div (z1 z2 z3 z4 z5 z6 : Int) :
    (deltaXZ_w z1 z2 z3 z4 z5 z6 : ℝ) / (25000000 : ℝ) ^ 3 =
      deltaX ((z1 : ℝ) / 25000000) ((z2 : ℝ) / 25000000) ((z3 : ℝ) / 25000000)
        ((z4 : ℝ) / 25000000) ((z5 : ℝ) / 25000000) ((z6 : ℝ) / 25000000) := by
  unfold deltaXZ_w deltaX
  push_cast
  ring

private theorem dX_wide_corners_ge :
    ∀ b1 b2 b3 b4 b5 b6 : Bool,
      (50 : Int) * 25000000 ^ 3 ≤
        deltaXZ_w (if b1 then 151626320 else 175668516) (if b2 then 100000000 else 200000000)
          (if b3 then 100000000 else 200000000) (if b4 then 100000000 else 200000000)
          (if b5 then 100000000 else 200000000) (if b6 then 100000000 else 200000000) := by
  decide

theorem dX_box_ge_wide (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1l : 6.0650528 ≤ x1) (h1h : x1 ≤ 7.02674064)
    (h2l : 4 ≤ x2) (h2h : x2 ≤ 8)
    (h3l : 4 ≤ x3) (h3h : x3 ≤ 8)
    (h4l : 4 ≤ x4) (h4h : x4 ≤ 8)
    (h5l : 4 ≤ x5) (h5h : x5 ≤ 8)
    (h6l : 4 ≤ x6) (h6h : x6 ≤ 8) :
    (50 : ℝ) ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  let c1 (b : Bool) : ℝ := if b then 6.0650528 else 7.02674064
  let c24 (b : Bool) : ℝ := if b then 4 else 8
  have hc : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      (50 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c24 b3) (c24 b4) (c24 b5) (c24 b6) := by
    intro b1 b2 b3 b4 b5 b6
    let z1 : Int := if b1 then 151626320 else 175668516
    let z2 : Int := if b2 then 100000000 else 200000000
    let z3 : Int := if b3 then 100000000 else 200000000
    let z4 : Int := if b4 then 100000000 else 200000000
    let z5 : Int := if b5 then 100000000 else 200000000
    let z6 : Int := if b6 then 100000000 else 200000000
    have hz : ((50 * 25000000 ^ 3 : Int) : ℝ) ≤ (deltaXZ_w z1 z2 z3 z4 z5 z6 : ℝ) :=
      Int.cast_le.mpr (dX_wide_corners_ge b1 b2 b3 b4 b5 b6)
    have hd : (50 : ℝ) ≤ deltaX ((z1 : ℝ) / 25000000) ((z2 : ℝ) / 25000000) ((z3 : ℝ) / 25000000)
        ((z4 : ℝ) / 25000000) ((z5 : ℝ) / 25000000) ((z6 : ℝ) / 25000000) := by
      rw [← deltaXZ_w_cast_div, le_div_iff₀ (by positivity)]
      push_cast at hz
      norm_num at hz ⊢
      linarith
    have e1 : (z1 : ℝ) / 25000000 = c1 b1 := by cases b1 <;> norm_num [z1, c1]
    have e2 : (z2 : ℝ) / 25000000 = c24 b2 := by cases b2 <;> norm_num [z2, c24]
    have e3 : (z3 : ℝ) / 25000000 = c24 b3 := by cases b3 <;> norm_num [z3, c24]
    have e4 : (z4 : ℝ) / 25000000 = c24 b4 := by cases b4 <;> norm_num [z4, c24]
    have e5 : (z5 : ℝ) / 25000000 = c24 b5 := by cases b5 <;> norm_num [z5, c24]
    have e6 : (z6 : ℝ) / 25000000 = c24 b6 := by cases b6 <;> norm_num [z6, c24]
    rwa [e1, e2, e3, e4, e5, e6] at hd
  have hpos24 : ∀ (b : Bool), 0 < c24 b := fun b => by cases b <;> norm_num [c24]
  have h6 : ∀ b1 b2 b3 b4 b5 : Bool,
      (50 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c24 b3) (c24 b4) (c24 b5) x6 := fun b1 b2 b3 b4 b5 =>
    le_trans (le_min (hc b1 b2 b3 b4 b5 true) (hc b1 b2 b3 b4 b5 false))
      (dX_concave_6 _ _ _ _ _ (hpos24 b3) 4 8 x6 h6l h6h (by norm_num))
  have h5 : ∀ b1 b2 b3 b4 : Bool,
      (50 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c24 b3) (c24 b4) x5 x6 := fun b1 b2 b3 b4 =>
    le_trans (le_min (h6 b1 b2 b3 b4 true) (h6 b1 b2 b3 b4 false))
      (dX_concave_5 _ _ _ _ _ (hpos24 b2) 4 8 x5 h5l h5h (by norm_num))
  have h4 : ∀ b1 b2 b3 : Bool,
      (50 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c24 b3) x4 x5 x6 := fun b1 b2 b3 =>
    le_trans (le_min (h5 b1 b2 b3 true) (h5 b1 b2 b3 false))
      (dX_concave_4 _ _ _ _ _ (by cases b1 <;> norm_num [c1]) 4 8 x4 h4l h4h (by norm_num))
  have h3 : ∀ b1 b2 : Bool,
      (50 : ℝ) ≤ deltaX (c1 b1) (c24 b2) x3 x4 x5 x6 := fun b1 b2 =>
    le_trans (le_min (h4 b1 b2 true) (h4 b1 b2 false))
      (dX_concave_3 _ _ _ _ _ (by linarith) 4 8 x3 h3l h3h (by norm_num))
  have h2 : ∀ b1 : Bool,
      (50 : ℝ) ≤ deltaX (c1 b1) x2 x3 x4 x5 x6 := fun b1 =>
    le_trans (le_min (h3 b1 true) (h3 b1 false))
      (dX_concave_2 _ _ _ _ _ (by linarith) 4 8 x2 h2l h2h (by norm_num))
  exact le_trans (le_min (h2 true) (h2 false))
    (dX_concave_1 _ _ _ _ _ (by linarith) 6.0650528 7.02674064 x1 h1l h1h (by norm_num))

private theorem rad2X_gt2_wide {x1 x2 x3 x4 x5 x6 : ℝ}
    (hd : (50 : ℝ) ≤ deltaX x1 x2 x3 x4 x5 x6)
    (hH : (0 : ℝ) < rhoX x1 x2 x3 x4 x5 x6 - 8 * deltaX x1 x2 x3 x4 x5 x6) :
    (2 : ℝ) < rad2X x1 x2 x3 x4 x5 x6 := by
  unfold rad2X
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- W3-1: `nliRestZTGIJCF4_0_1_1_1` (rad2 branch; `y3` subcritical). -/
theorem nliRestZTGIJCF4_0_1_1_1 : bank_ZTGIJCF4_0_1_1_1 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h3l' : (2 : ℝ) ≤ y3 := by simpa [bank_ZTGIJCF4lo] using h3l
  have h3h' : y3 ≤ 2 * hminus := by simpa [bank_ZTGIJCF4hi] using h3h
  have h4l' : 2 * hminus ≤ y4 := by simpa [bank_ZTGIJCF4lo] using h4l
  have h4h' : y4 ≤ Real.sqrt 8 := by simpa [bank_ZTGIJCF4hi] using h4h
  have h5l' : 2 * hminus ≤ y5 := by simpa [bank_ZTGIJCF4lo] using h5l
  have h5h' : y5 ≤ Real.sqrt 8 := by simpa [bank_ZTGIJCF4hi] using h5h
  have h6l' : 2 * hminus ≤ y6 := by simpa [bank_ZTGIJCF4lo] using h6l
  have h6h' : y6 ≤ Real.sqrt 8 := by simpa [bank_ZTGIJCF4hi] using h6h
  right
  have hx1l : (6.0650528 : ℝ) ≤ y1*y1 := sq_ge_hminus y1 h1l
  have hx1h : y1*y1 ≤ 7.02674064 := sq_le_hplus y1 (by linarith [mi_hminus_prop.1, h1l]) h1h
  have hx2l : (4 : ℝ) ≤ y2*y2 := sq_ge_4 y2 h2l
  have hx2h : y2*y2 ≤ 8 := sq_le_8 y2 (by linarith) (le_sqrt8 y2 h2h)
  have hx3l : (4 : ℝ) ≤ y3*y3 := sq_ge_4 y3 h3l'
  have hx3h : y3*y3 ≤ 8 := sq_le_8 y3 (by linarith) (le_sqrt8 y3 h3h')
  have hx4l : (6.0650528 : ℝ) ≤ y4*y4 := sq_ge_hminus y4 h4l'
  have hx4h : y4*y4 ≤ 8 := sq_le_8 y4 (by linarith [mi_hminus_prop.1]) h4h'
  have hx5l : (6.0650528 : ℝ) ≤ y5*y5 := sq_ge_hminus y5 h5l'
  have hx5h : y5*y5 ≤ 8 := sq_le_8 y5 (by linarith [mi_hminus_prop.1]) h5h'
  have hx6l : (6.0650528 : ℝ) ≤ y6*y6 := sq_ge_hminus y6 h6l'
  have hx6h : y6*y6 ≤ 8 := sq_le_8 y6 (by linarith [mi_hminus_prop.1]) h6h'
  have hx4w : (4 : ℝ) ≤ y4*y4 := by linarith [hx4l]
  have hx5w : (4 : ℝ) ≤ y5*y5 := by linarith [hx5l]
  have hx6w : (4 : ℝ) ≤ y6*y6 := by linarith [hx6l]
  have s6 := HW_6 6.0650528 (y6*y6) (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5)
    (by norm_num) hx6l hx6h hx1l hx1h hx2l hx2h hx3l hx3h hx4w hx4h hx5w hx5h
  have s5 := HW_5 6.0650528 (y5*y5) (y1*y1) (y2*y2) (y3*y3) (y4*y4) 6.0650528
    (by norm_num) hx5l hx5h hx1l hx1h hx2l hx2h hx3l hx3h hx4w hx4h (by norm_num) (by norm_num)
  have s4 := HW_4 6.0650528 (y4*y4) (y1*y1) (y2*y2) (y3*y3) 6.0650528 6.0650528
    (by norm_num) hx4l hx4h hx1l hx1h hx2l hx2h hx3l hx3h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have s3 := HW_3 4 (y3*y3) (y1*y1) (y2*y2) 6.0650528 6.0650528 6.0650528
    (by norm_num) hx3l hx3h hx1l hx1h hx2l hx2h (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num) (by norm_num)
  have s2 := HW_2 4 (y2*y2) (y1*y1) 4 6.0650528 6.0650528 6.0650528
    (by norm_num) hx2l hx2h hx1l hx1h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1 := HW_1 6.0650528 (y1*y1) 4 4 6.0650528 6.0650528 6.0650528
    (by norm_num) hx1l (by linarith [hx1h]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcorner : (69 : ℝ) ≤ rhoX 6.0650528 4 4 6.0650528 6.0650528 6.0650528 -
      8 * deltaX 6.0650528 4 4 6.0650528 6.0650528 6.0650528 := by
    norm_num [rhoX, deltaX]
  exact rad2X_gt2_wide (dX_box_ge_wide _ _ _ _ _ _ hx1l hx1h hx2l hx2h hx3l hx3h hx4w hx4h hx5w hx5h
    hx6w hx6h)
    (by linarith [hcorner, s1, s2, s3, s4, s5, s6])

end Kepler.NliBanks5
end

/-! ### Section: `NliBanks6` -/
section
/-!
Kepler.NliBanks6 — W3 lane `nli-unknown-w3`, task 3 (GCKBQEA), part 1.

The 32 vertex-line certificates for the quartic form

`gckbP = 4·x1·deltaX − (0.6936)²·(deltaX4)²`

on `x1 ∈ [6.06883225, 7.02674064]`, `x2 … x6 ∈ {4, 8}`.  Each line is proved
by a Bernstein certificate: `gckbP = P(end) + d·Q(d)` with `d = x1 − lo`
(or `hi − x1`), the cubic `Q` having positive Bernstein control points on
`[0, 0.95790839]` (so `Q ≥ 0` closes by `nlinarith`), and `P(end)` a positive
rational.  No certificates, no `sorry`/`axiom`/`native_decide`.
-/

namespace Kepler.NliBanks6
open Kepler.Text

/-- Polynomial obtained by squaring the dihedral comparison in the GCKB inequality. -/
noncomputable def gckbP (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  4 * x1 * deltaX x1 x2 x3 x4 x5 x6 - (0.6936 : ℝ)^2 * (deltaX4 x1 x2 x3 x4 x5 x6)^2

private theorem gckb_cubic_nonneg {d c0 c1 c2 c3 : ℝ} (hd0 : 0 ≤ d) (hdM : d ≤ 0.95790839)
    (hmin : 0 ≤ c0 + min c1 0 * 0.95790839 + min c2 0 * 0.95790839 ^ 2 + min c3 0 * 0.95790839 ^ 3)
      :
    0 ≤ c0 + c1 * d ^ 1 + c2 * d ^ 2 + c3 * d ^ 3 := by
  have hd2 : d ^ 2 ≤ 0.95790839 ^ 2 := by nlinarith
  have hd3 : d ^ 3 ≤ 0.95790839 ^ 3 := by
    calc d ^ 3 = d ^ 2 * d := by ring
      _ ≤ 0.95790839 ^ 2 * 0.95790839 := mul_le_mul hd2 hdM hd0 (by norm_num)
      _ = 0.95790839 ^ 3 := by ring
  have t1 : min c1 0 * 0.95790839 ≤ c1 * d ^ 1 := by
    rw [pow_one]
    exact le_trans (mul_le_mul_of_nonpos_left hdM (min_le_right _ _))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hd0)
  have t2 : min c2 0 * 0.95790839 ^ 2 ≤ c2 * d ^ 2 :=
    le_trans (mul_le_mul_of_nonpos_left hd2 (min_le_right _ _))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg d))
  have t3 : min c3 0 * 0.95790839 ^ 3 ≤ c3 * d ^ 3 :=
    le_trans (mul_le_mul_of_nonpos_left hd3 (min_le_right _ _))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hd0 3))
  linarith

private theorem gckb_line_pos {val C d c0 c1 c2 c3 : ℝ}
    (hkey : val = C + d * (c0 + c1 * d ^ 1 + c2 * d ^ 2 + c3 * d ^ 3))
    (hd0 : 0 ≤ d) (hdM : d ≤ 0.95790839) (hC : 0 < C)
    (hmin : 0 ≤ c0 + min c1 0 * 0.95790839 + min c2 0 * 0.95790839 ^ 2 + min c3 0 * 0.95790839 ^ 3)
      :
    0 < val := by
  rw [hkey]
  exact add_pos_of_pos_of_nonneg hC (mul_nonneg hd0 (gckb_cubic_nonneg hd0 hdM hmin))

/-- Vertex line `(4,4,4,4,4)` (min end = lo). -/
theorem line_44444 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 4 4 4 4 := by
  refine gckb_line_pos (show gckbP x1 4 4 4 4 4 =
    (1371643025988116813953272455467467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((15230376332715994177869357879/25000000000000000000000000) +
    (-1203296367213027357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-31220473780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,4,4,4,8)` (min end = lo). -/
theorem line_44448 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 4 4 4 8 := by
  refine gckb_line_pos (show gckbP x1 4 4 4 4 8 =
    (1470166333141451782737997003339467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((27203377242347381035045357879/25000000000000000000000000) +
    (-8497433740339357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-25206961780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,4,4,8,4)` (min end = lo). -/
theorem line_44484 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 4 4 8 4 := by
  refine gckb_line_pos (show gckbP x1 4 4 4 8 4 =
    (1470166333141451782737997003339467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((27203377242347381035045357879/25000000000000000000000000) +
    (-8497433740339357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-25206961780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,4,4,8,8)` (min end = lo). -/
theorem line_44488 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 4 4 8 8 := by
  refine gckb_line_pos (show gckbP x1 4 4 4 8 8 =
    (2285214231326073413616545551211467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((42391495576270095892221357879/25000000000000000000000000) +
    (801436731732348642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-19193449780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,4,8,4,4)` (min end = hi). -/
theorem line_44844 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 4 8 4 4 := by
  refine gckb_line_pos (show gckbP x1 4 4 8 4 4 =
    (870050553665273525003120728017875991/2384185791015625000000000000000000) + (7.02674064 - x1) *
    ((172610582662200488842631906721/95367431640625000000000000) +
    (-17123034007806668831947/30517578125000000000) * (7.02674064 - x1)^1 +
    (111137022780881/2441406250000) * (7.02674064 - x1)^2 + (-751689/1562500) * (7.02674064 - x1)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,4,8,4,8)` (min end = lo). -/
theorem line_44848 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 4 8 4 8 := by
  refine gckb_line_pos (show gckbP x1 4 4 8 4 8 =
    (2144366785456533928586559907595467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((19270198936862196320693357879/25000000000000000000000000) +
    (-3031827034685715357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-62233985780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,4,8,8,4)` (min end = lo). -/
theorem line_44884 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 4 8 8 4 := by
  refine gckb_line_pos (show gckbP x1 4 4 8 8 4 =
    (2144366785456533928586559907595467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((19270198936862196320693357879/25000000000000000000000000) +
    (-3031827034685715357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-62233985780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,4,8,8,8)` (min end = lo). -/
theorem line_44888 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 4 8 8 8 := by
  refine gckb_line_pos (show gckbP x1 4 4 8 8 8 =
    (3435460962837732001371284455467467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((53742381190493583177869357879/25000000000000000000000000) +
    (-1037028101213027357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-56220473780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,8,4,4,4)` (min end = lo). -/
theorem line_48444 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 8 4 4 4 := by
  refine gckb_line_pos (show gckbP x1 4 8 4 4 4 =
    (1470166333141451782737997003339467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((27203377242347381035045357879/25000000000000000000000000) +
    (-8497433740339357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-25206961780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,8,4,4,8)` (min end = lo). -/
theorem line_48448 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 8 4 4 8 := by
  refine gckb_line_pos (show gckbP x1 4 8 4 4 8 =
    (14232406617343522721551211467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((33238805063978767892221357879/25000000000000000000000000) +
    (1986301499732348642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-19193449780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,8,4,8,4)` (min end = lo). -/
theorem line_48484 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 8 4 8 4 := by
  refine gckb_line_pos (show gckbP x1 4 8 4 8 4 =
    (1641922354030566978569633551211467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((27884755520124431892221357879/25000000000000000000000000) +
    (193869115732348642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-19193449780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,8,4,8,8)` (min end = lo). -/
theorem line_48488 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 8 4 8 8 := by
  refine gckb_line_pos (show gckbP x1 4 8 4 8 8 =
    (1608268647335019201448182099083467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((43535300766047146749397357879/25000000000000000000000000) +
    (1803803281205036642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-13179937780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,8,8,4,4)` (min end = lo). -/
theorem line_48844 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 8 8 4 4 := by
  refine gckb_line_pos (show gckbP x1 4 8 8 4 4 =
    (2144366785456533928586559907595467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((19270198936862196320693357879/25000000000000000000000000) +
    (-3031827034685715357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-62233985780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,8,8,4,8)` (min end = lo). -/
theorem line_48848 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 8 8 4 8 := by
  refine gckb_line_pos (show gckbP x1 4 8 8 4 8 =
    (2991091815995630939277460455467467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((63547526966202255177869357879/25000000000000000000000000) +
    (147836666786972642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-56220473780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,8,8,8,4)` (min end = lo). -/
theorem line_48884 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 8 8 8 4 := by
  refine gckb_line_pos (show gckbP x1 4 8 8 8 4 =
    (3712584511580903070324372455467467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((48714559278347919177869357879/25000000000000000000000000) +
    (-1644595717213027357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-56220473780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(4,8,8,8,8)` (min end = lo). -/
theorem line_48888 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 4 8 8 8 8 := by
  refine gckb_line_pos (show gckbP x1 4 8 8 8 8 =
    (5075392510120609239109097003339467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((93128086587979306035045357879/25000000000000000000000000) +
    (1150203216259660642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-50206961780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,4,4,4,4)` (min end = lo). -/
theorem line_84444 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 4 4 4 4 := by
  refine gckb_line_pos (show gckbP x1 8 4 4 4 4 =
    (1470166333141451782737997003339467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((27203377242347381035045357879/25000000000000000000000000) +
    (-8497433740339357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-25206961780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,4,4,4,8)` (min end = lo). -/
theorem line_84448 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 4 4 4 8 := by
  refine gckb_line_pos (show gckbP x1 8 4 4 4 8 =
    (1641922354030566978569633551211467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((27884755520124431892221357879/25000000000000000000000000) +
    (193869115732348642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-19193449780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,4,4,8,4)` (min end = lo). -/
theorem line_84484 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 4 4 8 4 := by
  refine gckb_line_pos (show gckbP x1 8 4 4 8 4 =
    (14232406617343522721551211467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((33238805063978767892221357879/25000000000000000000000000) +
    (1986301499732348642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-19193449780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,4,4,8,8)` (min end = lo). -/
theorem line_84488 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 4 4 8 8 := by
  refine gckb_line_pos (show gckbP x1 8 4 4 8 8 =
    (1608268647335019201448182099083467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((43535300766047146749397357879/25000000000000000000000000) +
    (1803803281205036642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-13179937780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,4,8,4,4)` (min end = lo). -/
theorem line_84844 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 4 8 4 4 := by
  refine gckb_line_pos (show gckbP x1 8 4 8 4 4 =
    (2144366785456533928586559907595467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((19270198936862196320693357879/25000000000000000000000000) +
    (-3031827034685715357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-62233985780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,4,8,4,8)` (min end = lo). -/
theorem line_84848 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 4 8 4 8 := by
  refine gckb_line_pos (show gckbP x1 8 4 8 4 8 =
    (3712584511580903070324372455467467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((48714559278347919177869357879/25000000000000000000000000) +
    (-1644595717213027357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-56220473780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,4,8,8,4)` (min end = lo). -/
theorem line_84884 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 4 8 8 4 := by
  refine gckb_line_pos (show gckbP x1 8 4 8 8 4 =
    (2991091815995630939277460455467467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((63547526966202255177869357879/25000000000000000000000000) +
    (147836666786972642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-56220473780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,4,8,8,8)` (min end = lo). -/
theorem line_84888 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 4 8 8 8 := by
  refine gckb_line_pos (show gckbP x1 8 4 8 8 8 =
    (5075392510120609239109097003339467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((93128086587979306035045357879/25000000000000000000000000) +
    (1150203216259660642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-50206961780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,8,4,4,4)` (min end = lo). -/
theorem line_88444 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 8 4 4 4 := by
  refine gckb_line_pos (show gckbP x1 8 8 4 4 4 =
    (2285214231326073413616545551211467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((42391495576270095892221357879/25000000000000000000000000) +
    (801436731732348642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-19193449780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,8,4,4,8)` (min end = lo). -/
theorem line_88448 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 8 4 4 8 := by
  refine gckb_line_pos (show gckbP x1 8 8 4 4 8 =
    (1608268647335019201448182099083467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((43535300766047146749397357879/25000000000000000000000000) +
    (1803803281205036642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-13179937780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,8,4,8,4)` (min end = lo). -/
theorem line_88484 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 8 4 8 4 := by
  refine gckb_line_pos (show gckbP x1 8 8 4 8 4 =
    (1608268647335019201448182099083467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((43535300766047146749397357879/25000000000000000000000000) +
    (1803803281205036642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-13179937780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,8,4,8,8)` (min end = lo). -/
theorem line_88488 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 8 4 8 8 := by
  refine gckb_line_pos (show gckbP x1 8 8 4 8 8 =
    (2890744499175251651373642646955467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((60694223380115525606573357879/25000000000000000000000000) +
    (2421305062677724642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-7166425780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,8,8,4,4)` (min end = lo). -/
theorem line_88844 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 8 8 4 4 := by
  refine gckb_line_pos (show gckbP x1 8 8 8 4 4 =
    (3435460962837732001371284455467467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((53742381190493583177869357879/25000000000000000000000000) +
    (-1037028101213027357147/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-56220473780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,8,8,4,8)` (min end = lo). -/
theorem line_88848 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 8 8 4 8 := by
  refine gckb_line_pos (show gckbP x1 8 8 8 4 8 =
    (5075392510120609239109097003339467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((93128086587979306035045357879/25000000000000000000000000) +
    (1150203216259660642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-50206961780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,8,8,8,4)` (min end = lo). -/
theorem line_88884 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 8 8 8 4 := by
  refine gckb_line_pos (show gckbP x1 8 8 8 8 4 =
    (5075392510120609239109097003339467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((93128086587979306035045357879/25000000000000000000000000) +
    (1150203216259660642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-50206961780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Vertex line `(8,8,8,8,8)` (min end = lo). -/
theorem line_88888 (x1 : ℝ) (h1 : (6.06883225 : ℝ) ≤ x1) (h2 : x1 ≤ 7.02674064) :
    (0 : ℝ) < gckbP x1 8 8 8 8 8 := by
  refine gckb_line_pos (show gckbP x1 8 8 8 8 8 =
    (7754330067196095634940733551211467191/400000000000000000000000000000000) + (x1 - 6.06883225) *
    ((139049991265756356892221357879/25000000000000000000000000) +
    (2952569765732348642853/12500000000000000000) * (x1 - 6.06883225)^1 +
    (-44193449780681/1562500000000) * (x1 - 6.06883225)^2 + (-751689/1562500) * (x1 - 6.06883225)^3)
    by unfold gckbP deltaX deltaX4; ring)
    (by linarith) (by linarith) (by norm_num) (by norm_num)


end Kepler.NliBanks6
end

/-! ### Section: `NliBanks7` -/
section
/-!
Kepler.NliBanks7 — W3 lane `nli-unknown-w3`, task 3 (GCKBQEA), part 2.

* sharpened Marchal envelope `1.23175 ≤ hminus`
* `tan 0.606 < 0.6936` via `Real.sin_bound`/`Real.cos_bound` at `0.1515`
  and the quadruple-angle formula
* `gckbP` is concave in each of `x2 … x6` on the box.
-/

namespace Kepler.NliBanks7
open Kepler.Text
open Kepler.NliBanks6

private theorem marchalQuartic_lt_lmfun_123175 {h : ℝ} (h1 : 1.2 ≤ h) (h2 : h ≤ 1.23175) :
    marchalQuartic h < lmfun h := by
  have hs_lo : (1.41421356 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_hi : Real.sqrt 2 < 1.41421357 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hD : (0 : ℝ) < (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    have a : (0 : ℝ) < Real.sqrt 2 - 1 := by linarith
    have b : (0 : ℝ) < hplus - 1 := by rw [hplus]; norm_num
    positivity
  have hDge : (1.41421356 - 1) * 5 * (hplus - 1) ≤ (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    have b : (0 : ℝ) < 5 * (hplus - 1) := by rw [hplus]; norm_num
    nlinarith only [hs_lo, b]
  have hB : (0 : ℝ) < hplus - h := by rw [hplus]; linarith only [h2]
  have hC : (0 : ℝ) < 17 * h - 9 * h ^ 2 - 3 := by
    have hprod : (0 : ℝ) ≤ (h - 1.2) * (1.23175 - h) := mul_nonneg (by linarith only [h1]) (by
      linarith only [h2])
    nlinarith only [h1, h2, hprod]
  have hE : (0 : ℝ) < h0 - h := by rw [h0]; linarith only [h2]
  have hE1 : (0 : ℝ) < h0 - 1 := by rw [h0]; norm_num
  have hmq : marchalQuartic h =
      (Real.sqrt 2 - h) * (hplus - h) * (17 * h - 9 * h ^ 2 - 3) /
        ((Real.sqrt 2 - 1) * 5 * (hplus - 1)) := by
    unfold marchalQuartic
    have e : (Real.sqrt 2 - h) * (h - hplus) * (9 * h ^ 2 - 17 * h + 3)
        = (Real.sqrt 2 - h) * (hplus - h) * (17 * h - 9 * h ^ 2 - 3) := by ring
    rw [e]
  have hlm : lmfun h = (h0 - h) / (h0 - 1) := by
    unfold lmfun
    split_ifs with hlt
    · rfl
    · rw [h0] at hlt; linarith only [h2, hlt]
  have hkey : (0 : ℝ) < (h0 - h) * ((1.41421356 - 1) * 5 * (hplus - 1)) -
      (1.41421357 - h) * (hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1) := by
    rw [show h0 = (1.26 : ℝ) from rfl, show hplus = (1.3254 : ℝ) from rfl]
    have ht0 : (0 : ℝ) ≤ 1.23175 - h := by linarith only [h2]
    have htT : 1.23175 - h ≤ 0.03175 := by linarith only [h1]
    have h2t : (1.23175 - h) ^ 2 ≤ 0.03175 * (1.23175 - h) := by nlinarith only [ht0, htT]
    have h3t : (1.23175 - h) ^ 3 ≤ 0.03175 ^ 2 * (1.23175 - h) := by nlinarith only [ht0, htT, h2t]
    have h4t : (0 : ℝ) ≤ (1.23175 - h) ^ 4 := by positivity
    nlinarith only [ht0, htT, h2t, h3t, h4t]
  rw [hmq, hlm, div_lt_div_iff₀ hD hE1]
  have hBCE : (0 : ℝ) < (hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1) :=
    mul_pos (mul_pos hB hC) hE1
  have hp : (Real.sqrt 2 - h) * ((hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1))
      < (1.41421357 - h) * ((hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1)) :=
    mul_lt_mul_of_pos_right (by linarith) hBCE
  have hDge' : (h0 - h) * ((1.41421356 - 1) * 5 * (hplus - 1))
      ≤ (h0 - h) * ((Real.sqrt 2 - 1) * 5 * (hplus - 1)) :=
    mul_le_mul_of_nonneg_left hDge hE.le
  linarith [hp, hDge', hkey]

theorem hminus_ge_123175 : (1.23175 : ℝ) ≤ hminus := by
  obtain ⟨h1, -, hspec⟩ := mi_hminus_prop
  by_contra hcon
  push Not at hcon
  have hlt := marchalQuartic_lt_lmfun_123175 (h := hminus) h1 (le_of_lt hcon)
  rw [hspec] at hlt
  exact absurd hlt (lt_irrefl _)

theorem tan0606_lt : Real.tan (0.606 : ℝ) < 0.6936 := by
  have hx : |(0.1515 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by norm_num)]; norm_num
  have hs := Real.sin_bound (x := (0.1515 : ℝ)) hx
  have hc := Real.cos_bound (x := (0.1515 : ℝ)) hx
  have hsinle : Real.sin (0.1515 : ℝ) ≤ (0.1515 : ℝ) - 0.1515^3/6 + 0.1515^5/100 := by
    have h := (abs_le.mp hs).2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1515)] at h
    linarith
  have hcosge : (1 : ℝ) - 0.1515^2/2 - 0.1515^4*(5/96) ≤ Real.cos (0.1515 : ℝ) := by
    have h := (abs_le.mp hc).1
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1515)] at h
    linarith
  have hcospos : (0 : ℝ) < Real.cos (0.1515 : ℝ) := Real.cos_pos_of_le_one hx
  have hsinpos : (0 : ℝ) < Real.sin (0.1515 : ℝ) :=
    Real.sin_pos_of_pos_of_le_one (by norm_num) (by norm_num)
  have ht0 : (0 : ℝ) ≤ Real.tan (0.1515 : ℝ) := by
    rw [Real.tan_eq_sin_div_cos]
    exact le_of_lt (div_pos hsinpos hcospos)
  have htle : Real.tan (0.1515 : ℝ) ≤ 0.1527 := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcospos]
    have hSC : (0.1515 : ℝ) - 0.1515^3/6 + 0.1515^5/100
        ≤ 0.1527 * (1 - 0.1515^2/2 - 0.1515^4*(5/96)) := by norm_num
    nlinarith only [hsinle, hcosge, hSC]
  have h4 : Real.tan (4*(0.1515 : ℝ)) =
      4 * Real.tan (0.1515 : ℝ) * (1 - (Real.tan (0.1515 : ℝ))^2) /
        (1 - 6*(Real.tan (0.1515 : ℝ))^2 + (Real.tan (0.1515 : ℝ))^4) := by
    have h2 := Real.tan_two_mul (x := (0.1515 : ℝ))
    have h4b := Real.tan_two_mul (x := (2*(0.1515 : ℝ)))
    rw [show (2 : ℝ)*(2*0.1515) = 4*0.1515 by ring] at h4b
    rw [h2] at h4b
    have htne : (1 : ℝ) - (Real.tan (0.1515 : ℝ))^2 ≠ 0 := by nlinarith only [ht0, htle]
    convert h4b using 1
    field_simp
    ring
  have hden : (0 : ℝ) < 1 - 6*(Real.tan (0.1515 : ℝ))^2 + (Real.tan (0.1515 : ℝ))^4 := by
    nlinarith only [ht0, htle]
  have hg : (0 : ℝ) < 0.6936*(1 - 6*(Real.tan (0.1515 : ℝ))^2 + (Real.tan (0.1515 : ℝ))^4)
      - 4*Real.tan (0.1515 : ℝ)*(1 - (Real.tan (0.1515 : ℝ))^2) := by
    set t := Real.tan (0.1515 : ℝ)
    have key : 0.6936*(1 - 6*t^2 + t^4) - 4*t*(1 - t^2)
        = (0.6936*(1 - 6*0.1527^2 + 0.1527^4) - 4*0.1527*(1 - 0.1527^2))
          + (0.1527 - t)*(4 + 4.1616*(t + 0.1527) - 4*(t^2 + t*0.1527 + 0.1527^2)
              - 0.6936*(t + 0.1527)*(t^2 + 0.1527^2)) := by ring
    have hA : (0 : ℝ) < 0.6936*(1 - 6*0.1527^2 + 0.1527^4) - 4*0.1527*(1 - 0.1527^2) := by
      norm_num
    have hB : (0 : ℝ) ≤ 4 + 4.1616*(t + 0.1527) - 4*(t^2 + t*0.1527 + 0.1527^2)
        - 0.6936*(t + 0.1527)*(t^2 + 0.1527^2) := by
      have ht2 : t ^ 2 ≤ 0.1527 ^ 2 := by nlinarith only [ht0, htle]
      have ht3 : t ^ 3 ≤ 0.1527 ^ 3 := by nlinarith only [ht0, htle, ht2]
      nlinarith only [ht0, htle, ht2, ht3]
    have hC : (0 : ℝ) ≤ 0.1527 - t := by linarith only [htle]
    linarith only [key, hA, mul_nonneg hC hB]
  have hfin : 4 * Real.tan (0.1515 : ℝ) * (1 - (Real.tan (0.1515 : ℝ))^2) /
      (1 - 6*(Real.tan (0.1515 : ℝ))^2 + (Real.tan (0.1515 : ℝ))^4) < 0.6936 := by
    rw [div_lt_iff₀ hden]
    linarith [hg]
  rw [show (0.606 : ℝ) = 4*0.1515 by norm_num, h4]
  exact hfin

private theorem min_le_of_concave_diff (a b t fa fb ft A : ℝ)
    (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) (hA : 0 ≤ A)
    (hkey : ft - ((b - t) / (b - a) * fa + (1 - (b - t) / (b - a)) * fb) = A * (t - a) * (b - t)) :
    min fa fb ≤ ft := by
  have hba : (0 : ℝ) < b - a := by linarith
  have h0 : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith) hba.le
  have h1 : (b - t) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
  have hmin : min fa fb ≤ (b - t) / (b - a) * fa + (1 - (b - t) / (b - a)) * fb := by
    nlinarith only [h0, h1, min_le_left fa fb, min_le_right fa fb]
  have hnn : 0 ≤ A * (t - a) * (b - t) :=
    mul_nonneg (mul_nonneg hA (by linarith)) (by linarith)
  linarith

private theorem gckb_quad_nonneg {u v w : ℝ}
    (hu : 6.06883225 ≤ u) (hv : v ≤ 8) (hw : 4 ≤ w) :
    (0 : ℝ) ≤ (751689*u^2 - 1503378*u*v + 7753378*u*w + 751689*v^2 - 1503378*v*w + 751689*w^2) /
      1562500 := by
  have hsq : (0 : ℝ) ≤ 751689 * (u - v) ^ 2 := by positivity
  have hlin : (0 : ℝ) ≤ 751689 * w + 7753378 * u - 1503378 * v := by linarith
  have hmul : (0 : ℝ) ≤ w * (751689 * w + 7753378 * u - 1503378 * v) :=
    mul_nonneg (by linarith) hlin
  have hexp : 751689*u^2 - 1503378*u*v + 7753378*u*w + 751689*v^2 - 1503378*v*w + 751689*w^2 =
      751689*(u - v)^2 + w*(751689*w + 7753378*u - 1503378*v) := by ring
  rw [hexp]
  exact div_nonneg (by linarith [hsq, hmul]) (by norm_num)

/-- `gckbP` is concave in `x2` on the box. -/
theorem P_concave_2 (x1 x3 x4 x5 x6 : ℝ)
    (h1l : (6.06883225 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064)
    (_h3 : (4 : ℝ) ≤ x3) (h3h : x3 ≤ 8) (_h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8)
    (h5 : (4 : ℝ) ≤ x5) (_h5h : x5 ≤ 8) (_h6 : (4 : ℝ) ≤ x6) (_h6h : x6 ≤ 8)
    (a b t : ℝ) (_ha : (4 : ℝ) ≤ a) (_hb : a ≤ b) (_hbh : b ≤ (8 : ℝ)) (hab : a < b)
    (hat : a ≤ t) (htb : t ≤ b) :
    min (gckbP x1 a x3 x4 x5 x6) (gckbP x1 b x3 x4 x5 x6) ≤ gckbP x1 t x3 x4 x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ _ hat htb hab (gckb_quad_nonneg h1l h3h h5)
    (by have hba : b - a ≠ 0 := (by linarith); field_simp; unfold gckbP deltaX deltaX4; ring)

/-- `gckbP` is concave in `x3` on the box. -/
theorem P_concave_3 (x1 x2 x4 x5 x6 : ℝ)
    (h1l : (6.06883225 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064)
    (_h2 : (4 : ℝ) ≤ x2) (h2h : x2 ≤ 8) (_h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8)
    (_h5 : (4 : ℝ) ≤ x5) (_h5h : x5 ≤ 8) (h6 : (4 : ℝ) ≤ x6) (_h6h : x6 ≤ 8)
    (a b t : ℝ) (_ha : (4 : ℝ) ≤ a) (_hb : a ≤ b) (_hbh : b ≤ (8 : ℝ)) (hab : a < b)
    (hat : a ≤ t) (htb : t ≤ b) :
    min (gckbP x1 x2 a x4 x5 x6) (gckbP x1 x2 b x4 x5 x6) ≤ gckbP x1 x2 t x4 x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ _ hat htb hab (gckb_quad_nonneg h1l h2h h6)
    (by have hba : b - a ≠ 0 := (by linarith); field_simp; unfold gckbP deltaX deltaX4; ring)

/-- `gckbP` is concave in `x4` on the box. -/
theorem P_concave_4 (x1 x2 x3 x5 x6 : ℝ)
    (_h1l : (6.06883225 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064)
    (_h2 : (4 : ℝ) ≤ x2) (_h2h : x2 ≤ 8) (_h3 : (4 : ℝ) ≤ x3) (_h3h : x3 ≤ 8)
    (_h5 : (4 : ℝ) ≤ x5) (_h5h : x5 ≤ 8) (_h6 : (4 : ℝ) ≤ x6) (_h6h : x6 ≤ 8)
    (a b t : ℝ) (_ha : (4 : ℝ) ≤ a) (_hb : a ≤ b) (_hbh : b ≤ (8 : ℝ)) (hab : a < b)
    (hat : a ≤ t) (htb : t ≤ b) :
    min (gckbP x1 x2 x3 a x5 x6) (gckbP x1 x2 x3 b x5 x6) ≤ gckbP x1 x2 x3 t x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (4628378 * x1 ^ 2 / 781250) hat htb hab (by positivity)
    (by have hba : b - a ≠ 0 := (by linarith); field_simp; unfold gckbP deltaX deltaX4; ring)

/-- `gckbP` is concave in `x5` on the box. -/
theorem P_concave_5 (x1 x2 x3 x4 x6 : ℝ)
    (h1l : (6.06883225 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064)
    (h2 : (4 : ℝ) ≤ x2) (_h2h : x2 ≤ 8) (_h3 : (4 : ℝ) ≤ x3) (_h3h : x3 ≤ 8)
    (_h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8) (_h6 : (4 : ℝ) ≤ x6) (h6h : x6 ≤ 8)
    (a b t : ℝ) (_ha : (4 : ℝ) ≤ a) (_hb : a ≤ b) (_hbh : b ≤ (8 : ℝ)) (hab : a < b)
    (hat : a ≤ t) (htb : t ≤ b) :
    min (gckbP x1 x2 x3 x4 a x6) (gckbP x1 x2 x3 x4 b x6) ≤ gckbP x1 x2 x3 x4 t x6 :=
  min_le_of_concave_diff a b t _ _ _ _ hat htb hab (gckb_quad_nonneg h1l h6h h2)
    (by have hba : b - a ≠ 0 := (by linarith); field_simp; unfold gckbP deltaX deltaX4; ring)

/-- `gckbP` is concave in `x6` on the box. -/
theorem P_concave_6 (x1 x2 x3 x4 x5 : ℝ)
    (h1l : (6.06883225 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064)
    (_h2 : (4 : ℝ) ≤ x2) (_h2h : x2 ≤ 8) (h3 : (4 : ℝ) ≤ x3) (_h3h : x3 ≤ 8)
    (_h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8) (_h5 : (4 : ℝ) ≤ x5) (h5h : x5 ≤ 8)
    (a b t : ℝ) (_ha : (4 : ℝ) ≤ a) (_hb : a ≤ b) (_hbh : b ≤ (8 : ℝ)) (hab : a < b)
    (hat : a ≤ t) (htb : t ≤ b) :
    min (gckbP x1 x2 x3 x4 x5 a) (gckbP x1 x2 x3 x4 x5 b) ≤ gckbP x1 x2 x3 x4 x5 t :=
  min_le_of_concave_diff a b t _ _ _ _ hat htb hab (gckb_quad_nonneg h1l h5h h3)
    (by have hba : b - a ≠ 0 := (by linarith); field_simp; unfold gckbP deltaX deltaX4; ring)

end Kepler.NliBanks7
end
