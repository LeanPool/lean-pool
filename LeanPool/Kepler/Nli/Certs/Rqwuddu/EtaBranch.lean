/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

public import LeanPool.Kepler.Nli.Kernels.TextBridges.IneqClosureDefs
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks3

/-!
# Eta Branch

Kepler.Nli.Rqwuddu.EtaBranch — lane `6d-rqwuddu-w1`, Phase 1 partial asset.

`bank_RQWUDDU` (`Kepler.Text.PackingAuto21/Part01.lean:823`) is

  `dihY y1 … y6 > 0.76 ∨ eta_y y1 y2 y6 ^ 2 > 2 ∨ eta_y y1 y3 y5 ^ 2 > 2`

on `[2hminus, 2hplus] × [2, √8]⁵`.  `eta_y` is a transparent alias of
`Kepler.Text.etaY` (`Part01.lean:63`), so the 2nd and 3rd disjuncts are
`etaY y1 ya yb ^ 2 > 2` for `(ya, yb) = (y2, y6)` resp. `(y3, y5)`.

This file proves the two **eta cylinders** of the 3-way cover of that bank:

  `2 < etaY y1 ya yb ^ 2`  on  `y1 ∈ [2.4635, 2.6508]`, `ya ∈ [2, √8]`,
  `yb ∈ [2.726, √8]`.

Route (exact rational arithmetic only; no interval arithmetic, no `atan`):

* `etaY y1 ya yb ^ 2 = x1·x2·x6 / upsX x1 x2 x6` with `x· = y·²` and
  `upsX > 0` (`Real.sq_sqrt`), so the goal is the polynomial inequality
  `0 < x1·x2·x6 − 2·upsX x1 x2 x6 =: etaP x1 x2 x6`;
* `upsX` and `etaP` are monotone in each of `x1, x2, x6` on the cell (the
  three identities `upsX_succ_*` / `etaP_succ_*` are `ring` facts; the
  brackets are bounded below by the cell bounds and closed by `nlinarith`);
* hence both are bounded below by their value at the corner
  `(x1lo, 4, x6lo) = (6.06883225, 4, 7.431076)`, where
  `upsX = 2307675083919/25600000000 > 90` and
  `etaP = 837590342657/8000000000000 > 0` (exact rationals).

No `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section


namespace Kepler.Nli.Rqwuddu
open Kepler.Text

/-- `x1·x2·x6 − 2·upsX x1 x2 x6`, the numerator of `etaY² − 2`. -/
noncomputable def etaP (x1 x2 x6 : ℝ) : ℝ :=
  x1 * x2 * x6 - 2 * upsX x1 x2 x6

/-! ## Monotonicity identities (the differences are single products) -/

theorem upsX_succ_1 (x1 x1' x2 x6 : ℝ) :
    upsX x1 x2 x6 - upsX x1' x2 x6
      = (x1 - x1') * (2 * (x2 + x6) - (x1 + x1')) := by
  unfold upsX; ring

theorem upsX_succ_2 (x1 x2 x2' x6 : ℝ) :
    upsX x1 x2 x6 - upsX x1 x2' x6
      = (x2 - x2') * (2 * (x1 + x6) - (x2 + x2')) := by
  unfold upsX; ring

theorem upsX_succ_6 (x1 x2 x6 x6' : ℝ) :
    upsX x1 x2 x6 - upsX x1 x2 x6'
      = (x6 - x6') * (2 * (x1 + x2) - (x6 + x6')) := by
  unfold upsX; ring

theorem etaP_succ_1 (x1 x1' x2 x6 : ℝ) :
    etaP x1 x2 x6 - etaP x1' x2 x6
      = (x1 - x1') * (2 * (x1 + x1') + x2 * x6 - 4 * x2 - 4 * x6) := by
  unfold etaP upsX; ring

theorem etaP_succ_2 (x1 x2 x2' x6 : ℝ) :
    etaP x1 x2 x6 - etaP x1 x2' x6
      = (x2 - x2') * (2 * (x2 + x2') + x1 * x6 - 4 * x1 - 4 * x6) := by
  unfold etaP upsX; ring

theorem etaP_succ_6 (x1 x2 x6 x6' : ℝ) :
    etaP x1 x2 x6 - etaP x1 x2 x6'
      = (x6 - x6') * (2 * (x6 + x6') + x1 * x2 - 4 * x1 - 4 * x2) := by
  unfold etaP upsX; ring

/-! ## The cell bounds, transported from the corner -/

/-- `upsX > 90` on the eta cell (`x1 ∈ [6.06883225, 7.02674064]`,
`x2 ∈ [4, 8]`, `x6 ∈ [7.431076, 8]`), by three monotone steps from the
corner `(6.06883225, 4, 7.431076)`, where it equals
`2307675083919/25600000000`. -/
theorem upsX_cell_gt {x1 x2 x6 : ℝ}
    (h1l : (6.06883225 : ℝ) ≤ x1) (h1h : x1 ≤ 7.02674064)
    (h2l : (4 : ℝ) ≤ x2) (h2h : x2 ≤ 8)
    (h6l : (7.431076 : ℝ) ≤ x6) (h6h : x6 ≤ 8) :
    (90 : ℝ) < upsX x1 x2 x6 := by
  have h1 : upsX (6.06883225 : ℝ) x2 x6 ≤ upsX x1 x2 x6 := by
    have h := upsX_succ_1 x1 6.06883225 x2 x6
    have hb : (0 : ℝ) ≤ 2 * (x2 + x6) - (x1 + 6.06883225) := by nlinarith
    have hd : (0 : ℝ) ≤ x1 - 6.06883225 := by linarith
    nlinarith [h, mul_nonneg hd hb]
  have h2 : upsX (6.06883225 : ℝ) 4 x6 ≤ upsX (6.06883225 : ℝ) x2 x6 := by
    have h := upsX_succ_2 6.06883225 x2 4 x6
    have hb : (0 : ℝ) ≤ 2 * ((6.06883225 : ℝ) + x6) - (x2 + 4) := by nlinarith
    have hd : (0 : ℝ) ≤ x2 - 4 := by linarith
    nlinarith [h, mul_nonneg hd hb]
  have h3 : upsX (6.06883225 : ℝ) 4 7.431076 ≤ upsX (6.06883225 : ℝ) 4 x6 := by
    have h := upsX_succ_6 6.06883225 4 x6 7.431076
    have hb : (0 : ℝ) ≤ 2 * ((6.06883225 : ℝ) + 4) - (x6 + 7.431076) := by nlinarith
    have hd : (0 : ℝ) ≤ x6 - 7.431076 := by linarith
    nlinarith [h, mul_nonneg hd hb]
  have hc : (90 : ℝ) < upsX (6.06883225 : ℝ) 4 7.431076 := by
    unfold upsX; norm_num
  linarith

/-- `etaP > 0` on the eta cell, by three monotone steps from the corner
`(6.06883225, 4, 7.431076)`, where it equals
`837590342657/8000000000000`. -/
theorem etaP_cell_pos {x1 x2 x6 : ℝ}
    (h1l : (6.06883225 : ℝ) ≤ x1) (h1h : x1 ≤ 7.02674064)
    (h2l : (4 : ℝ) ≤ x2) (h2h : x2 ≤ 8)
    (h6l : (7.431076 : ℝ) ≤ x6) (h6h : x6 ≤ 8) :
    (0 : ℝ) < etaP x1 x2 x6 := by
  let _ := h1h; let _ := h2h; let _ := h6h
  have h1 : etaP (6.06883225 : ℝ) x2 x6 ≤ etaP x1 x2 x6 := by
    have h := etaP_succ_1 x1 6.06883225 x2 x6
    have hb : (0 : ℝ) ≤ 2 * (x1 + 6.06883225) + x2 * x6 - 4 * x2 - 4 * x6 := by
      nlinarith [mul_le_mul h2l h6l (by norm_num) (by linarith : (0 : ℝ) ≤ x2)]
    have hd : (0 : ℝ) ≤ x1 - 6.06883225 := by linarith
    nlinarith [h, mul_nonneg hd hb]
  have h2 : etaP (6.06883225 : ℝ) 4 x6 ≤ etaP (6.06883225 : ℝ) x2 x6 := by
    have h := etaP_succ_2 6.06883225 x2 4 x6
    have hb : (0 : ℝ) ≤ 2 * (x2 + 4) + (6.06883225 : ℝ) * x6 - 4 * 6.06883225 - 4 * x6 := by
      nlinarith [mul_le_mul h2h h6h (by linarith : (0 : ℝ) ≤ x6) (by norm_num : (0 : ℝ) ≤ (8 : ℝ))]
    have hd : (0 : ℝ) ≤ x2 - 4 := by linarith
    nlinarith [h, mul_nonneg hd hb]
  have h3 : etaP (6.06883225 : ℝ) 4 7.431076 ≤ etaP (6.06883225 : ℝ) 4 x6 := by
    have h := etaP_succ_6 6.06883225 4 x6 7.431076
    have hb : (0 : ℝ) ≤ 2 * (x6 + 7.431076) + (6.06883225 : ℝ) * 4 - 4 * 6.06883225
        - 4 * 4 := by
      nlinarith [mul_le_mul h6h (by norm_num : (4 : ℝ) ≤ 4) (by norm_num)
        (by norm_num : (0 : ℝ) ≤ 8)]
    have hd : (0 : ℝ) ≤ x6 - 7.431076 := by linarith
    nlinarith [h, mul_nonneg hd hb]
  have hc : (0 : ℝ) < etaP (6.06883225 : ℝ) 4 7.431076 := by
    unfold etaP upsX; norm_num
  linarith

/-! ## The eta cylinder -/

/-- **Second/third disjunct on the eta cylinder.**  For `y1 ∈ [2.4635, 2.6508]`,
`ya ∈ [2, √8]`, `yb ∈ [2.726, √8]`:  `etaY y1 ya yb ^ 2 > 2`.

Instantiated at `(ya, yb) = (y2, y6)` this is the second disjunct of
`bank_RQWUDDU`; at `(y3, y5)` the third (the statement is symmetric in the
last two arguments by construction of `etaY`). -/
theorem etaY_sq_gt_two_of_cell {y1 ya yb : ℝ}
    (h1l : (2.4635 : ℝ) ≤ y1) (h1h : y1 ≤ 2.6508)
    (hal : (2 : ℝ) ≤ ya) (hah : ya ≤ Real.sqrt 8)
    (hbl : (2.726 : ℝ) ≤ yb) (hbh : yb ≤ Real.sqrt 8) :
    (2 : ℝ) < etaY y1 ya yb ^ 2 := by
  set x1 := y1 * y1 with hx1
  set x2 := ya * ya with hx2
  set x6 := yb * yb with hx6
  have hx1l : (6.06883225 : ℝ) ≤ x1 := by
    rw [hx1]; nlinarith
  have hx1h : x1 ≤ 7.02674064 := by
    rw [hx1]; nlinarith
  have hx2l : (4 : ℝ) ≤ x2 := by rw [hx2]; exact Kepler.NliBanks3.sq_ge_4 ya hal
  have hx2h : x2 ≤ 8 := by rw [hx2]; exact Kepler.NliBanks3.sq_le_8 ya (by linarith) hah
  have hx6l : (7.431076 : ℝ) ≤ x6 := by rw [hx6]; nlinarith
  have hx6h : x6 ≤ 8 := by rw [hx6]; exact Kepler.NliBanks3.sq_le_8 yb (by linarith) hbh
  have hU : (0 : ℝ) < upsX x1 x2 x6 := lt_trans (by norm_num) (upsX_cell_gt hx1l hx1h hx2l hx2h hx6l
    hx6h)
  have hP : (0 : ℝ) < etaP x1 x2 x6 := etaP_cell_pos hx1l hx1h hx2l hx2h hx6l hx6h
  have hz : (0 : ℝ) < x1 * x2 * x6 / upsX x1 x2 x6 := by
    apply div_pos _ hU
    have : (0 : ℝ) < x2 := by linarith
    positivity
  have hsq : etaY y1 ya yb ^ 2 = x1 * x2 * x6 / upsX x1 x2 x6 := by
    unfold etaY etaX
    rw [hx1, hx2, hx6, Real.sq_sqrt hz.le]
  rw [hsq, lt_div_iff₀ hU]
  unfold etaP at hP
  linarith

end Kepler.Nli.Rqwuddu
