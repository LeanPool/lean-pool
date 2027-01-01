/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Kc.TaumMonoBridge

/-!
# Taum Slot Kit

Kepler.Nli.Kc.TaumSlotKit.Kit — lane `taum-kit-a-slots-w1` (2026-12-09).

A-parameterized slot-derivative kit for the `taum + a·dihY` combo (v10 residual
taum family 2608321088x / 3508342905 / 1611600345x), extending the landed
`TaumMonoBridge` mechanism (clean slots `y4`/`y5`) to the `y6` clean slot and
packing the three CLEAN slots into a uniform, rotation-independent
dimension-reduction interface.  (The DIRTY slots `y1`/`y3` live in the sibling
module `TaumSlotKitDirty`; `y2` is covered by the wing symmetry
`taumCombo_wing` of `TaumMonoBridge`.)

Consumes ONLY landed public assets (`TaumMonoBridge`, `Gamma4Deriv2`).
No statement of an existing module is touched.

Contents.
1. `taumCombo_hasDerivAt_y6` — the `y6` clean-slot derivative (cyclic twin of
   `taumCombo_hasDerivAt_y4/_y5`; coefficients rotated `(rho y3, rho y1 + a,
   rho y2)` on the base triple `(xrr y1 y2 y6, xrr y2 y3 y4, xrr y1 y3 y5)`).
2. `taumCombo_deriv_pos_y6` and NEGATIVE twins `taumCombo_deriv_neg_y4/_y5/_y6`
   — sign of the slot derivative = sign of `num1` (denominator positive).
3. `taumCombo_deriv_eq_y4/_y5/_y6` — the exact derivative formula as an
   equality (`deriv = num1/D · 8·y_i/(y_j·y_k)`, `D > 0` explicit).
4. `taumCombo_deriv_abs_le_y4/_y5/_y6` — magnitude bound parametric in
   `|num1|` (the shape consumed by cell-contraction in a branch-and-bound).
5. `abs_image_le_of_deriv_abs_le` — MVT image bound on an interval.
6. `taumCombo_diffOn_y4/_y5/_y6` + `taumCombo_monoOn_y4/_y5/_y6` +
   `taumCombo_antiOn_y4/_y5/_y6` — interval monotonicity: constant sign of
   `num1` on an interval forces MonotoneOn/AntitoneOn of the combo there.
   THIS IS THE HONEST SHAPE FOR NON-MONOTONE SLOTS: no monotonicity is
   claimed; the tree supplies the interval and the `num1` sign per split.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Kc

open Kepler.Text
open Filter
open scoped Topology


/-! ## 0. Private helpers (TaumMonoBridge keeps its twins private) -/

private theorem pi_add_sol0' : Real.pi + sol0 = (1 + const1) * Real.pi := by
  rw [← pi_mul_const1]
  field_simp

private theorem deltaY_cont_slot6 (y1 y2 y3 y4 y5 : ℝ) :
    Continuous (fun q => deltaY y1 y2 y3 y4 y5 q) := by
  unfold deltaY deltaX
  continuity

/-! ## 1. The `y6` clean-slot derivative -/

/-- `y6`-slot derivative (roles of the `xrr` triple cycled once more from
`taumCombo_hasDerivAt_y5`). -/
theorem taumCombo_hasDerivAt_y6 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu6 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    HasDerivAt (fun q => taum y1 y2 y3 y4 y5 q + a * dihY y1 y2 y3 y4 y5 q)
      ((num1 (rho y3) (rho y1 + a) (rho y2) (xrr y1 y2 y6) (xrr y2 y3 y4)
          (xrr y1 y3 y5)
        / (2 * xrr y1 y2 y6 * (16 - xrr y1 y2 y6)
           * Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4)
             (xrr y1 y3 y5))))
        * (8 * y6 / (y1 * y2))) y6 := by
  have hcyc : deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
      = deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    unfold deltaX; ring
  have hx6 := (xrr_bounds_2_p22 y1 y2 y6 hy1 hy2 hy6).mp hu6
  have hΔ : 0 < deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5) := by
    rw [hcyc, delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2)
      (ne_of_gt hy3)]
    positivity
  have hG := comboG_hasDerivAt (rho y3) (rho y1 + a) (rho y2)
    (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5) hx6.1 hx6.2 hΔ
  have hxrr : HasDerivAt (fun q => xrr y1 y2 q) (8 * y6 / (y1 * y2)) y6 :=
    ((derived_form_xrr_p22 y1 y2 y6) ⟨hy1, hy2⟩).hasDerivAt (by simp)
  have hcomp := hG.comp y6 hxrr
  refine hcomp.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q in 𝓝 y6, 0 < deltaY y1 y2 y3 y4 y5 q :=
    (deltaY_cont_slot6 y1 y2 y3 y4 y5).continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hd))
  filter_upwards [hev] with q hq
  rw [Function.comp_apply, ← pi_add_sol0']
  have hkey := taumCombo_eq_xrr a y1 y2 y3 y4 y5 q hy1 hy2 hy3 hq
  linear_combination hkey

/-- Derivative positivity in the `y6` slot. -/
theorem taumCombo_deriv_pos_y6 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu6 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hnum : 0 < num1 (rho y3) (rho y1 + a) (rho y2) (xrr y1 y2 y6)
      (xrr y2 y3 y4) (xrr y1 y3 y5)) :
    0 < deriv (fun q => taum y1 y2 y3 y4 y5 q + a * dihY y1 y2 y3 y4 y5 q) y6 := by
  have hhd := (taumCombo_hasDerivAt_y6 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy6 hd
    hu6).deriv
  rw [hhd]
  have hx6 := (xrr_bounds_2_p22 y1 y2 y6 hy1 hy2 hy6).mp hu6
  have hΔ : 0 < deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5) := by
    have hcyc : deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
        = deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
      unfold deltaX; ring
    rw [hcyc, delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2)
      (ne_of_gt hy3)]
    positivity
  have h16 : 0 < (16:ℝ) - xrr y1 y2 y6 := by linarith [hx6.2]
  have hsqrt : 0 < Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4)
      (xrr y1 y3 y5)) := Real.sqrt_pos.mpr hΔ
  have hden : 0 < 2 * xrr y1 y2 y6 * (16 - xrr y1 y2 y6)
      * Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)) := by
    have hA : 0 < 2 * xrr y1 y2 y6 := by have := hx6.1; linarith
    exact mul_pos (mul_pos hA h16) hsqrt
  exact mul_pos (div_pos hnum hden)
    (div_pos (by nlinarith [hy6]) (mul_pos hy1 hy2))

/-! ## 2. Negative sign twins (falsification direction for tree splits) -/

/-- Derivative negativity in the `y4` slot (`num1 < 0`). -/
theorem taumCombo_deriv_neg_y4 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hnum : num1 (rho y1 + a) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5)
      (xrr y1 y2 y6) < 0) :
    deriv (fun q => taum y1 y2 y3 q y5 y6 + a * dihY y1 y2 y3 q y5 y6) y4 < 0 := by
  have hhd := (taumCombo_hasDerivAt_y4 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hd
    hu4).deriv
  rw [hhd]
  have hx4 := (xrr_bounds_2_p22 y2 y3 y4 hy2 hy3 hy4).mp hu4
  have hΔ : 0 < deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2)
      (ne_of_gt hy3)]
    positivity
  have h16 : 0 < (16:ℝ) - xrr y2 y3 y4 := by linarith [hx4.2]
  have hsqrt : 0 < Real.sqrt (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5)
      (xrr y1 y2 y6)) := Real.sqrt_pos.mpr hΔ
  have hden : 0 < 2 * xrr y2 y3 y4 * (16 - xrr y2 y3 y4)
      * Real.sqrt (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)) := by
    have hA : 0 < 2 * xrr y2 y3 y4 := by have := hx4.1; linarith
    exact mul_pos (mul_pos hA h16) hsqrt
  have hC : 0 < 8 * y4 / (y2 * y3) := div_pos (by nlinarith [hy4])
    (mul_pos hy2 hy3)
  have h1 : num1 (rho y1 + a) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5)
      (xrr y1 y2 y6) / (2 * xrr y2 y3 y4 * (16 - xrr y2 y3 y4)
      * Real.sqrt (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6))) < 0 := by
    have h2 : (-num1 (rho y1 + a) (rho y2) (rho y3) (xrr y2 y3 y4)
        (xrr y1 y3 y5) (xrr y1 y2 y6)) / (2 * xrr y2 y3 y4 * (16 - xrr y2 y3 y4)
        * Real.sqrt (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5)
          (xrr y1 y2 y6))) > 0 :=
      div_pos (neg_pos.mpr hnum) hden
    rw [neg_div] at h2
    simpa using h2
  nlinarith [h1, hC]

/-- Derivative negativity in the `y5` slot (`num1 < 0`). -/
theorem taumCombo_deriv_neg_y5 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hnum : num1 (rho y2) (rho y3) (rho y1 + a) (xrr y1 y3 y5) (xrr y1 y2 y6)
      (xrr y2 y3 y4) < 0) :
    deriv (fun q => taum y1 y2 y3 y4 q y6 + a * dihY y1 y2 y3 y4 q y6) y5 < 0 := by
  have hhd := (taumCombo_hasDerivAt_y5 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy5 hd
    hu5).deriv
  rw [hhd]
  have hx5 := (xrr_bounds_2_p22 y1 y3 y5 hy1 hy3 hy5).mp hu5
  have hcyc : deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4)
      = deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    unfold deltaX; ring
  have hΔ : 0 < deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4) := by
    rw [hcyc, delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2)
      (ne_of_gt hy3)]
    positivity
  have h16 : 0 < (16:ℝ) - xrr y1 y3 y5 := by linarith [hx5.2]
  have hsqrt : 0 < Real.sqrt (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6)
      (xrr y2 y3 y4)) := Real.sqrt_pos.mpr hΔ
  have hden : 0 < 2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5)
      * Real.sqrt (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4)) := by
    have hA : 0 < 2 * xrr y1 y3 y5 := by have := hx5.1; linarith
    exact mul_pos (mul_pos hA h16) hsqrt
  have hC : 0 < 8 * y5 / (y1 * y3) := div_pos (by nlinarith [hy5])
    (mul_pos hy1 hy3)
  have h1 : num1 (rho y2) (rho y3) (rho y1 + a) (xrr y1 y3 y5) (xrr y1 y2 y6)
      (xrr y2 y3 y4) / (2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5)
      * Real.sqrt (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6)
        (xrr y2 y3 y4))) < 0 := by
    have h2 : (-num1 (rho y2) (rho y3) (rho y1 + a) (xrr y1 y3 y5)
        (xrr y1 y2 y6) (xrr y2 y3 y4)) / (2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5)
        * Real.sqrt (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6)
          (xrr y2 y3 y4))) > 0 :=
      div_pos (neg_pos.mpr hnum) hden
    rw [neg_div] at h2
    simpa using h2
  nlinarith [h1, hC]

/-- Derivative negativity in the `y6` slot (`num1 < 0`). -/
theorem taumCombo_deriv_neg_y6 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu6 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hnum : num1 (rho y3) (rho y1 + a) (rho y2) (xrr y1 y2 y6) (xrr y2 y3 y4)
      (xrr y1 y3 y5) < 0) :
    deriv (fun q => taum y1 y2 y3 y4 y5 q + a * dihY y1 y2 y3 y4 y5 q) y6 < 0 := by
  have hhd := (taumCombo_hasDerivAt_y6 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy6 hd
    hu6).deriv
  rw [hhd]
  have hx6 := (xrr_bounds_2_p22 y1 y2 y6 hy1 hy2 hy6).mp hu6
  have hΔ : 0 < deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5) := by
    have hcyc : deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
        = deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
      unfold deltaX; ring
    rw [hcyc, delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2)
      (ne_of_gt hy3)]
    positivity
  have h16 : 0 < (16:ℝ) - xrr y1 y2 y6 := by linarith [hx6.2]
  have hsqrt : 0 < Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4)
      (xrr y1 y3 y5)) := Real.sqrt_pos.mpr hΔ
  have hden : 0 < 2 * xrr y1 y2 y6 * (16 - xrr y1 y2 y6)
      * Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)) := by
    have hA : 0 < 2 * xrr y1 y2 y6 := by have := hx6.1; linarith
    exact mul_pos (mul_pos hA h16) hsqrt
  have hC : 0 < 8 * y6 / (y1 * y2) := div_pos (by nlinarith [hy6])
    (mul_pos hy1 hy2)
  have h1 : num1 (rho y3) (rho y1 + a) (rho y2) (xrr y1 y2 y6) (xrr y2 y3 y4)
      (xrr y1 y3 y5) / (2 * xrr y1 y2 y6 * (16 - xrr y1 y2 y6)
      * Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4)
        (xrr y1 y3 y5))) < 0 := by
    have h2 : (-num1 (rho y3) (rho y1 + a) (rho y2) (xrr y1 y2 y6)
        (xrr y2 y3 y4) (xrr y1 y3 y5)) / (2 * xrr y1 y2 y6 * (16 - xrr y1 y2 y6)
        * Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4)
          (xrr y1 y3 y5))) > 0 :=
      div_pos (neg_pos.mpr hnum) hden
    rw [neg_div] at h2
    simpa using h2
  nlinarith [h1, hC]

/-! ## 3. Exact derivative formulas -/

/-- Exact `y4`-slot derivative formula. -/
theorem taumCombo_deriv_eq_y4 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    deriv (fun q => taum y1 y2 y3 q y5 y6 + a * dihY y1 y2 y3 q y5 y6) y4
      = num1 (rho y1 + a) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5)
          (xrr y1 y2 y6)
        / (2 * xrr y2 y3 y4 * (16 - xrr y2 y3 y4)
           * Real.sqrt (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5)
             (xrr y1 y2 y6)))
        * (8 * y4 / (y2 * y3)) :=
  (taumCombo_hasDerivAt_y4 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hd hu4).deriv

/-- Exact `y5`-slot derivative formula. -/
theorem taumCombo_deriv_eq_y5 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    deriv (fun q => taum y1 y2 y3 y4 q y6 + a * dihY y1 y2 y3 y4 q y6) y5
      = num1 (rho y2) (rho y3) (rho y1 + a) (xrr y1 y3 y5) (xrr y1 y2 y6)
          (xrr y2 y3 y4)
        / (2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5)
           * Real.sqrt (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6)
             (xrr y2 y3 y4)))
        * (8 * y5 / (y1 * y3)) :=
  (taumCombo_hasDerivAt_y5 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy5 hd hu5).deriv

/-- Exact `y6`-slot derivative formula. -/
theorem taumCombo_deriv_eq_y6 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu6 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    deriv (fun q => taum y1 y2 y3 y4 y5 q + a * dihY y1 y2 y3 y4 y5 q) y6
      = num1 (rho y3) (rho y1 + a) (rho y2) (xrr y1 y2 y6) (xrr y2 y3 y4)
          (xrr y1 y3 y5)
        / (2 * xrr y1 y2 y6 * (16 - xrr y1 y2 y6)
           * Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4)
             (xrr y1 y3 y5)))
        * (8 * y6 / (y1 * y2)) :=
  (taumCombo_hasDerivAt_y6 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy6 hd hu6).deriv

/-! ## 4. Magnitude bounds -/

/-- `y4`-slot magnitude bound, parametric in `|num1|` (denominator explicit
and positive).  Consumed by cell contraction: `|F(q) − F(p)|` on a box is
controlled via `abs_image_le_of_deriv_abs_le`. -/
theorem taumCombo_deriv_abs_le_y4 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    |deriv (fun q => taum y1 y2 y3 q y5 y6 + a * dihY y1 y2 y3 q y5 y6) y4|
      ≤ |num1 (rho y1 + a) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5)
          (xrr y1 y2 y6)|
        / (2 * xrr y2 y3 y4 * (16 - xrr y2 y3 y4)
           * Real.sqrt (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5)
             (xrr y1 y2 y6)))
        * (8 * y4 / (y2 * y3)) := by
  rw [taumCombo_deriv_eq_y4 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hd hu4,
    abs_mul, abs_div]
  have hx4 := (xrr_bounds_2_p22 y2 y3 y4 hy2 hy3 hy4).mp hu4
  have hΔ : 0 < deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2)
      (ne_of_gt hy3)]
    positivity
  have hD : 0 < 2 * xrr y2 y3 y4 * (16 - xrr y2 y3 y4)
      * Real.sqrt (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)) := by
    have hA : 0 < 2 * xrr y2 y3 y4 := by have := hx4.1; linarith
    have h16 : 0 < (16:ℝ) - xrr y2 y3 y4 := by linarith [hx4.2]
    exact mul_pos (mul_pos hA h16) (Real.sqrt_pos.mpr hΔ)
  have hC : 0 < 8 * y4 / (y2 * y3) :=
    div_pos (by nlinarith [hy4]) (mul_pos hy2 hy3)
  rw [abs_of_pos hD, abs_of_pos hC]

/-- `y5`-slot magnitude bound, parametric in `|num1|`. -/
theorem taumCombo_deriv_abs_le_y5 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    |deriv (fun q => taum y1 y2 y3 y4 q y6 + a * dihY y1 y2 y3 y4 q y6) y5|
      ≤ |num1 (rho y2) (rho y3) (rho y1 + a) (xrr y1 y3 y5) (xrr y1 y2 y6)
          (xrr y2 y3 y4)|
        / (2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5)
           * Real.sqrt (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6)
             (xrr y2 y3 y4)))
        * (8 * y5 / (y1 * y3)) := by
  rw [taumCombo_deriv_eq_y5 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy5 hd hu5,
    abs_mul, abs_div]
  have hx5 := (xrr_bounds_2_p22 y1 y3 y5 hy1 hy3 hy5).mp hu5
  have hΔ : 0 < deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4) := by
    have hcyc : deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4)
        = deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
      unfold deltaX; ring
    rw [hcyc, delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2)
      (ne_of_gt hy3)]
    positivity
  have hD : 0 < 2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5)
      * Real.sqrt (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4)) := by
    have hA : 0 < 2 * xrr y1 y3 y5 := by have := hx5.1; linarith
    have h16 : 0 < (16:ℝ) - xrr y1 y3 y5 := by linarith [hx5.2]
    exact mul_pos (mul_pos hA h16) (Real.sqrt_pos.mpr hΔ)
  have hC : 0 < 8 * y5 / (y1 * y3) :=
    div_pos (by nlinarith [hy5]) (mul_pos hy1 hy3)
  rw [abs_of_pos hD, abs_of_pos hC]

/-- `y6`-slot magnitude bound, parametric in `|num1|`. -/
theorem taumCombo_deriv_abs_le_y6 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu6 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    |deriv (fun q => taum y1 y2 y3 y4 y5 q + a * dihY y1 y2 y3 y4 y5 q) y6|
      ≤ |num1 (rho y3) (rho y1 + a) (rho y2) (xrr y1 y2 y6) (xrr y2 y3 y4)
          (xrr y1 y3 y5)|
        / (2 * xrr y1 y2 y6 * (16 - xrr y1 y2 y6)
           * Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4)
             (xrr y1 y3 y5)))
        * (8 * y6 / (y1 * y2)) := by
  rw [taumCombo_deriv_eq_y6 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy6 hd hu6,
    abs_mul, abs_div]
  have hx6 := (xrr_bounds_2_p22 y1 y2 y6 hy1 hy2 hy6).mp hu6
  have hΔ : 0 < deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5) := by
    have hcyc : deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
        = deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
      unfold deltaX; ring
    rw [hcyc, delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2)
      (ne_of_gt hy3)]
    positivity
  have hD : 0 < 2 * xrr y1 y2 y6 * (16 - xrr y1 y2 y6)
      * Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)) := by
    have hA : 0 < 2 * xrr y1 y2 y6 := by have := hx6.1; linarith
    have h16 : 0 < (16:ℝ) - xrr y1 y2 y6 := by linarith [hx6.2]
    exact mul_pos (mul_pos hA h16) (Real.sqrt_pos.mpr hΔ)
  have hC : 0 < 8 * y6 / (y1 * y2) :=
    div_pos (by nlinarith [hy6]) (mul_pos hy1 hy2)
  rw [abs_of_pos hD, abs_of_pos hC]

/-! ## 5. Interval wrappers (MVT) -/

/-- MVT image bound: `|F q − F p| ≤ B·(q − p)` when `|deriv| ≤ B` on the open
interval. -/
theorem abs_image_le_of_deriv_abs_le {F : ℝ → ℝ} {p q B : ℝ} (hpq : p ≤ q)
    (hcont : ContinuousOn F (Set.Icc p q))
    (hdiff : DifferentiableOn ℝ F (Set.Ioo p q))
    (hB : ∀ c ∈ Set.Ioo p q, |deriv F c| ≤ B) :
    |F q - F p| ≤ B * (q - p) := by
  rcases hpq.eq_or_lt with heq | hlt
  · rw [heq]
    simp
  · obtain ⟨c, hc, hcder⟩ := exists_deriv_eq_slope F hlt hcont hdiff
    have hqp : 0 < q - p := by linarith
    have hBc := hB c hc
    rw [hcder, abs_div, abs_of_pos hqp] at hBc
    rwa [div_le_iff₀ hqp] at hBc

/-! ## 6. Interval differentiability and monotonicity -/

/-! The honest shape for non-monotone slots: NO monotonicity is claimed
globally.  The tree supplies an interval `[p, q]` and a per-point `num1` sign;
the kit certifies MonotoneOn / AntitoneOn there (via MVT). -/

/-- Differentiability of the combo at every point of a closed interval
(`y4` slot). -/
theorem taumCombo_diffOn_y4 (a y1 y2 y3 p q y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 c y5 y6
      ∧ 0 < upsX (y2 * y2) (y3 * y3) (c * c)) :
    DifferentiableOn ℝ (fun c => taum y1 y2 y3 c y5 y6 + a * dihY y1 y2 y3 c y5 y6)
      (Set.Icc p q) := by
  let _ := hpq
  intro c hc
  obtain ⟨hdc, huc⟩ := hbox c hc
  have h := taumCombo_hasDerivAt_y4 a y1 y2 y3 c y5 y6 hy1 hy2 hy3
    (lt_of_lt_of_le hp hc.1) hdc huc
  exact (HasDerivAt.differentiableAt h).differentiableWithinAt

/-- Differentiability of the combo at every point of a closed interval
(`y5` slot). -/
theorem taumCombo_diffOn_y5 (a y1 y2 y3 y4 p q y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 c y6
      ∧ 0 < upsX (y1 * y1) (y3 * y3) (c * c)) :
    DifferentiableOn ℝ (fun c => taum y1 y2 y3 y4 c y6 + a * dihY y1 y2 y3 y4 c y6)
      (Set.Icc p q) := by
  let _ := hpq
  intro c hc
  obtain ⟨hdc, huc⟩ := hbox c hc
  have h := taumCombo_hasDerivAt_y5 a y1 y2 y3 y4 c y6 hy1 hy2 hy3
    (lt_of_lt_of_le hp hc.1) hdc huc
  exact (HasDerivAt.differentiableAt h).differentiableWithinAt

/-- Differentiability of the combo at every point of a closed interval
(`y6` slot). -/
theorem taumCombo_diffOn_y6 (a y1 y2 y3 y4 y5 p q : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 y5 c
      ∧ 0 < upsX (y1 * y1) (y2 * y2) (c * c)) :
    DifferentiableOn ℝ (fun c => taum y1 y2 y3 y4 y5 c + a * dihY y1 y2 y3 y4 y5 c)
      (Set.Icc p q) := by
  let _ := hpq
  intro c hc
  obtain ⟨hdc, huc⟩ := hbox c hc
  have h := taumCombo_hasDerivAt_y6 a y1 y2 y3 y4 y5 c hy1 hy2 hy3
    (lt_of_lt_of_le hp hc.1) hdc huc
  exact (HasDerivAt.differentiableAt h).differentiableWithinAt

/-- `num1 > 0` on the interior of `[p, q]` forces the combo to be monotone
there (`y4` slot). -/
theorem taumCombo_monoOn_y4 (a y1 y2 y3 p q y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 c y5 y6
      ∧ 0 < upsX (y2 * y2) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Ioo p q, 0 < num1 (rho y1 + a) (rho y2) (rho y3)
      (xrr y2 y3 c) (xrr y1 y3 y5) (xrr y1 y2 y6)) :
    MonotoneOn (fun c => taum y1 y2 y3 c y5 y6 + a * dihY y1 y2 y3 c y5 y6)
      (Set.Icc p q) := by
  let _ := hpq
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with heq | hlt
  · rw [heq]
  · have hx0 : 0 < x := lt_of_lt_of_le hp hx.1
    have hbox' : ∀ c ∈ Set.Icc x y, 0 < deltaY y1 y2 y3 c y5 y6
        ∧ 0 < upsX (y2 * y2) (y3 * y3) (c * c) :=
      fun c hc => hbox c (Set.Icc_subset_Icc hx.1 hy.2 hc)
    have hdiffIcc : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 c y5 y6 + a * dihY y1 y2 y3 c y5 y6)
        (Set.Icc x y) := taumCombo_diffOn_y4 a y1 y2 y3 x y y5 y6 hy1 hy2 hy3 hx0 hlt.le hbox'
    have hcont : ContinuousOn
        (fun c => taum y1 y2 y3 c y5 y6 + a * dihY y1 y2 y3 c y5 y6)
        (Set.Icc x y) := DifferentiableOn.continuousOn hdiffIcc
    have hdiffIoo : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 c y5 y6 + a * dihY y1 y2 y3 c y5 y6)
        (Set.Ioo x y) := hdiffIcc.mono (Set.Ioo_subset_Icc_self)
    exact le_of_lt (mono_lt_of_deriv_pos hlt hcont hdiffIoo (fun c hc =>
      taumCombo_deriv_pos_y4 a y1 y2 y3 c y5 y6 hy1 hy2 hy3
        (lt_of_le_of_lt hx0.le hc.1)
        (hbox' c (Set.Ioo_subset_Icc_self hc)).1
        (hbox' c (Set.Ioo_subset_Icc_self hc)).2
        (hnum c (Set.Ioo_subset_Ioo hx.1 hy.2 hc))))

/-- `num1 > 0` on the interior of `[p, q]` forces the combo to be monotone
there (`y5` slot). -/
theorem taumCombo_monoOn_y5 (a y1 y2 y3 y4 p q y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 c y6
      ∧ 0 < upsX (y1 * y1) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Ioo p q, 0 < num1 (rho y2) (rho y3) (rho y1 + a)
      (xrr y1 y3 c) (xrr y1 y2 y6) (xrr y2 y3 y4)) :
    MonotoneOn (fun c => taum y1 y2 y3 y4 c y6 + a * dihY y1 y2 y3 y4 c y6)
      (Set.Icc p q) := by
  let _ := hpq
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with heq | hlt
  · rw [heq]
  · have hx0 : 0 < x := lt_of_lt_of_le hp hx.1
    have hbox' : ∀ c ∈ Set.Icc x y, 0 < deltaY y1 y2 y3 y4 c y6
        ∧ 0 < upsX (y1 * y1) (y3 * y3) (c * c) :=
      fun c hc => hbox c (Set.Icc_subset_Icc hx.1 hy.2 hc)
    have hdiffIcc : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 y4 c y6 + a * dihY y1 y2 y3 y4 c y6)
        (Set.Icc x y) := taumCombo_diffOn_y5 a y1 y2 y3 y4 x y y6 hy1 hy2 hy3 hx0 hlt.le hbox'
    have hcont : ContinuousOn
        (fun c => taum y1 y2 y3 y4 c y6 + a * dihY y1 y2 y3 y4 c y6)
        (Set.Icc x y) := DifferentiableOn.continuousOn hdiffIcc
    have hdiffIoo : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 y4 c y6 + a * dihY y1 y2 y3 y4 c y6)
        (Set.Ioo x y) := hdiffIcc.mono (Set.Ioo_subset_Icc_self)
    exact le_of_lt (mono_lt_of_deriv_pos hlt hcont hdiffIoo (fun c hc =>
      taumCombo_deriv_pos_y5 a y1 y2 y3 y4 c y6 hy1 hy2 hy3
        (lt_of_le_of_lt hx0.le hc.1)
        (hbox' c (Set.Ioo_subset_Icc_self hc)).1
        (hbox' c (Set.Ioo_subset_Icc_self hc)).2
        (hnum c (Set.Ioo_subset_Ioo hx.1 hy.2 hc))))

/-- `num1 > 0` on the interior of `[p, q]` forces the combo to be monotone
there (`y6` slot). -/
theorem taumCombo_monoOn_y6 (a y1 y2 y3 y4 y5 p q : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 y5 c
      ∧ 0 < upsX (y1 * y1) (y2 * y2) (c * c))
    (hnum : ∀ c ∈ Set.Ioo p q, 0 < num1 (rho y3) (rho y1 + a) (rho y2)
      (xrr y1 y2 c) (xrr y2 y3 y4) (xrr y1 y3 y5)) :
    MonotoneOn (fun c => taum y1 y2 y3 y4 y5 c + a * dihY y1 y2 y3 y4 y5 c)
      (Set.Icc p q) := by
  let _ := hpq
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with heq | hlt
  · rw [heq]
  · have hx0 : 0 < x := lt_of_lt_of_le hp hx.1
    have hbox' : ∀ c ∈ Set.Icc x y, 0 < deltaY y1 y2 y3 y4 y5 c
        ∧ 0 < upsX (y1 * y1) (y2 * y2) (c * c) :=
      fun c hc => hbox c (Set.Icc_subset_Icc hx.1 hy.2 hc)
    have hdiffIcc : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 y4 y5 c + a * dihY y1 y2 y3 y4 y5 c)
        (Set.Icc x y) := taumCombo_diffOn_y6 a y1 y2 y3 y4 y5 x y hy1 hy2 hy3 hx0 hlt.le hbox'
    have hcont : ContinuousOn
        (fun c => taum y1 y2 y3 y4 y5 c + a * dihY y1 y2 y3 y4 y5 c)
        (Set.Icc x y) := DifferentiableOn.continuousOn hdiffIcc
    have hdiffIoo : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 y4 y5 c + a * dihY y1 y2 y3 y4 y5 c)
        (Set.Ioo x y) := hdiffIcc.mono (Set.Ioo_subset_Icc_self)
    exact le_of_lt (mono_lt_of_deriv_pos hlt hcont hdiffIoo (fun c hc =>
      taumCombo_deriv_pos_y6 a y1 y2 y3 y4 y5 c hy1 hy2 hy3
        (lt_of_le_of_lt hx0.le hc.1)
        (hbox' c (Set.Ioo_subset_Icc_self hc)).1
        (hbox' c (Set.Ioo_subset_Icc_self hc)).2
        (hnum c (Set.Ioo_subset_Ioo hx.1 hy.2 hc))))

/-- `num1 < 0` on the interior of `[p, q]` forces the combo to be antitone
there (`y4` slot). -/
theorem taumCombo_antiOn_y4 (a y1 y2 y3 p q y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 c y5 y6
      ∧ 0 < upsX (y2 * y2) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Ioo p q, num1 (rho y1 + a) (rho y2) (rho y3)
      (xrr y2 y3 c) (xrr y1 y3 y5) (xrr y1 y2 y6) < 0) :
    AntitoneOn (fun c => taum y1 y2 y3 c y5 y6 + a * dihY y1 y2 y3 c y5 y6)
      (Set.Icc p q) := by
  let _ := hpq
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with heq | hlt
  · rw [heq]
  · have hx0 : 0 < x := lt_of_lt_of_le hp hx.1
    have hbox' : ∀ c ∈ Set.Icc x y, 0 < deltaY y1 y2 y3 c y5 y6
        ∧ 0 < upsX (y2 * y2) (y3 * y3) (c * c) :=
      fun c hc => hbox c (Set.Icc_subset_Icc hx.1 hy.2 hc)
    have hdiffIcc : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 c y5 y6 + a * dihY y1 y2 y3 c y5 y6)
        (Set.Icc x y) := taumCombo_diffOn_y4 a y1 y2 y3 x y y5 y6 hy1 hy2 hy3 hx0 hlt.le hbox'
    have hcont : ContinuousOn
        (fun c => taum y1 y2 y3 c y5 y6 + a * dihY y1 y2 y3 c y5 y6)
        (Set.Icc x y) := DifferentiableOn.continuousOn hdiffIcc
    have hdiffIoo : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 c y5 y6 + a * dihY y1 y2 y3 c y5 y6)
        (Set.Ioo x y) := hdiffIcc.mono (Set.Ioo_subset_Icc_self)
    obtain ⟨c, hc, hcder⟩ := exists_deriv_eq_slope
      (fun c => taum y1 y2 y3 c y5 y6 + a * dihY y1 y2 y3 c y5 y6) hlt hcont hdiffIoo
    have hn := taumCombo_deriv_neg_y4 a y1 y2 y3 c y5 y6 hy1 hy2 hy3
      (lt_of_le_of_lt hx0.le hc.1)
      (hbox' c (Set.Ioo_subset_Icc_self hc)).1
      (hbox' c (Set.Ioo_subset_Icc_self hc)).2
      (hnum c (Set.Ioo_subset_Ioo hx.1 hy.2 hc))
    rw [hcder] at hn
    have hyx : 0 < y - x := by linarith
    rw [div_lt_iff₀ hyx, zero_mul] at hn
    linarith

/-- `num1 < 0` on the interior of `[p, q]` forces the combo to be antitone
there (`y5` slot). -/
theorem taumCombo_antiOn_y5 (a y1 y2 y3 y4 p q y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 c y6
      ∧ 0 < upsX (y1 * y1) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Ioo p q, num1 (rho y2) (rho y3) (rho y1 + a)
      (xrr y1 y3 c) (xrr y1 y2 y6) (xrr y2 y3 y4) < 0) :
    AntitoneOn (fun c => taum y1 y2 y3 y4 c y6 + a * dihY y1 y2 y3 y4 c y6)
      (Set.Icc p q) := by
  let _ := hpq
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with heq | hlt
  · rw [heq]
  · have hx0 : 0 < x := lt_of_lt_of_le hp hx.1
    have hbox' : ∀ c ∈ Set.Icc x y, 0 < deltaY y1 y2 y3 y4 c y6
        ∧ 0 < upsX (y1 * y1) (y3 * y3) (c * c) :=
      fun c hc => hbox c (Set.Icc_subset_Icc hx.1 hy.2 hc)
    have hdiffIcc : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 y4 c y6 + a * dihY y1 y2 y3 y4 c y6)
        (Set.Icc x y) := taumCombo_diffOn_y5 a y1 y2 y3 y4 x y y6 hy1 hy2 hy3 hx0 hlt.le hbox'
    have hcont : ContinuousOn
        (fun c => taum y1 y2 y3 y4 c y6 + a * dihY y1 y2 y3 y4 c y6)
        (Set.Icc x y) := DifferentiableOn.continuousOn hdiffIcc
    have hdiffIoo : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 y4 c y6 + a * dihY y1 y2 y3 y4 c y6)
        (Set.Ioo x y) := hdiffIcc.mono (Set.Ioo_subset_Icc_self)
    obtain ⟨c, hc, hcder⟩ := exists_deriv_eq_slope
      (fun c => taum y1 y2 y3 y4 c y6 + a * dihY y1 y2 y3 y4 c y6) hlt hcont hdiffIoo
    have hn := taumCombo_deriv_neg_y5 a y1 y2 y3 y4 c y6 hy1 hy2 hy3
      (lt_of_le_of_lt hx0.le hc.1)
      (hbox' c (Set.Ioo_subset_Icc_self hc)).1
      (hbox' c (Set.Ioo_subset_Icc_self hc)).2
      (hnum c (Set.Ioo_subset_Ioo hx.1 hy.2 hc))
    rw [hcder] at hn
    have hyx : 0 < y - x := by linarith
    rw [div_lt_iff₀ hyx, zero_mul] at hn
    linarith

/-- `num1 < 0` on the interior of `[p, q]` forces the combo to be antitone
there (`y6` slot). -/
theorem taumCombo_antiOn_y6 (a y1 y2 y3 y4 y5 p q : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 y5 c
      ∧ 0 < upsX (y1 * y1) (y2 * y2) (c * c))
    (hnum : ∀ c ∈ Set.Ioo p q, num1 (rho y3) (rho y1 + a) (rho y2)
      (xrr y1 y2 c) (xrr y2 y3 y4) (xrr y1 y3 y5) < 0) :
    AntitoneOn (fun c => taum y1 y2 y3 y4 y5 c + a * dihY y1 y2 y3 y4 y5 c)
      (Set.Icc p q) := by
  let _ := hpq
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with heq | hlt
  · rw [heq]
  · have hx0 : 0 < x := lt_of_lt_of_le hp hx.1
    have hbox' : ∀ c ∈ Set.Icc x y, 0 < deltaY y1 y2 y3 y4 y5 c
        ∧ 0 < upsX (y1 * y1) (y2 * y2) (c * c) :=
      fun c hc => hbox c (Set.Icc_subset_Icc hx.1 hy.2 hc)
    have hdiffIcc : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 y4 y5 c + a * dihY y1 y2 y3 y4 y5 c)
        (Set.Icc x y) := taumCombo_diffOn_y6 a y1 y2 y3 y4 y5 x y hy1 hy2 hy3 hx0 hlt.le hbox'
    have hcont : ContinuousOn
        (fun c => taum y1 y2 y3 y4 y5 c + a * dihY y1 y2 y3 y4 y5 c)
        (Set.Icc x y) := DifferentiableOn.continuousOn hdiffIcc
    have hdiffIoo : DifferentiableOn ℝ
        (fun c => taum y1 y2 y3 y4 y5 c + a * dihY y1 y2 y3 y4 y5 c)
        (Set.Ioo x y) := hdiffIcc.mono (Set.Ioo_subset_Icc_self)
    obtain ⟨c, hc, hcder⟩ := exists_deriv_eq_slope
      (fun c => taum y1 y2 y3 y4 y5 c + a * dihY y1 y2 y3 y4 y5 c) hlt hcont hdiffIoo
    have hn := taumCombo_deriv_neg_y6 a y1 y2 y3 y4 y5 c hy1 hy2 hy3
      (lt_of_le_of_lt hx0.le hc.1)
      (hbox' c (Set.Ioo_subset_Icc_self hc)).1
      (hbox' c (Set.Ioo_subset_Icc_self hc)).2
      (hnum c (Set.Ioo_subset_Ioo hx.1 hy.2 hc))
    rw [hcder] at hn
    have hyx : 0 < y - x := by linarith
    rw [div_lt_iff₀ hyx, zero_mul] at hn
    linarith

end Kepler.Nli.Kc
