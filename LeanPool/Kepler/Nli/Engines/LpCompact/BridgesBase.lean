/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreSound
public import LeanPool.Kepler.Nli.Certs.Kc.Kit.TaumSlotKitExt

public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4Deriv4
public import LeanPool.Kepler.Text.Trig.EulerAssembly

/-!
# Bridges Base

Kepler.Nli.Engines.LpCompact.BridgesBase — Analytic Bridges & DAG Fold Soundness for `LpCompact`.

Compiled ONCE for the entire LP debt family (all 89 open LP debts).
Contents:
1. **Dirty-slot `taumCombo` derivative & monotonicity** (`dirtyDerivAlg`,
   `taumCombo_hasDerivAt_y1_alg`, `taumCombo_monoOn_y1/y2/y3_alg`,
   `taumCombo_antiOn_y1/y2/y3_alg`, plus `slotDerivY3` wrapper `taumCombo_monoOn_y3`).
2. **Euler-factored `taumCombo` identity** (`taumCombo_eq_eulerTaum`) via landed
   `EulerAssembly.ea4_sol_x_sol_euler_x`.
3. **Zero-`atan` Cosine Elimination (`CosElim`)** (`cos_dihY_eq_d4_div_sqrt_ups`,
   `sin_poly11_bound`, `dihY_gt_of_cosElim`, `dihY_lt_of_cosElim`) covering ALL 56
   `LP-DIH-AFFINE` debts via `-sin(L - pi/2)` degree-11 Taylor polynomial.
4. **Exp-Concavity unimodality lemma** (`min_at_endpoints_of_exp_concave`, W1–W3 ready).
5. **Compositional `FoldI evalLpFunI` & end-to-end tree soundness** for all 4 DAG
   builders (`cleanDeriv_pos_of_tree`, `dirtyDeriv_pos_of_tree`,
   `eulerTaum_pos_of_tree`, `cosElim_pos_of_tree`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain arctan_shift_lo
  euler_deltaX_eq dX4_S_eq deltaXY sumX)
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)
open Filter
open scoped Topology


/-! ## 1. Analytic Bridge 1: Direct Algebraic Dirty-Slot Derivative (`y1 / y2 / y3`) -/

/-- Exact 1-`atan` algebraic derivative of `taumCombo` in the first slot (for arbitrary
weights `(e1, e2, e3)` on `(dih1, dih2, dih3)` with `e1 = rho y1 + a1`, `e2 = rho y2 + a2`,
`e3 = rho y3 + a3`, matching `mkDirtyDerivNodes` verbatim). -/
noncomputable def dirtyDerivCore (e1 e2 e3 y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let u126 := upsX x1 x2 x6
  let u135 := upsX x1 x3 x5
  let d4_1 := deltaX4 x1 x2 x3 x4 x5 x6
  let d4_2 := deltaX4 x2 x3 x1 x5 x6 x4
  let d4_3 := deltaX4 x3 x1 x2 x6 x4 x5
  let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) +
    d4_1 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 - x1) * u135⁻¹)
  let g2 := (y1 * y2⁻¹) * (-(x2 - x3 + x4) + d4_2 * ((x2 + x6 - x1) * u126⁻¹))
  let g3 := (y1 * y3⁻¹) * (-(x3 - x2 + x4) + d4_3 * ((x3 + x5 - x1) * u135⁻¹))
  dihY y1 y2 y3 y4 y5 y6 * ((25 / 13 : ℝ) * const1) +
    (e1 * g1 + e2 * g2 + e3 * g3) * (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))⁻¹

/-- Slot-indexed dirty derivative matching `mkDirtyDerivNodes kDirty false aDih`. -/
noncomputable def dirtyDerivSlot (kDirty : Fin 3) (a y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  match kDirty.val with
  | 0 => dirtyDerivCore (rho y1 + a) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  | 1 => dirtyDerivCore (rho y2) (rho y3) (rho y1 + a) y2 y3 y1 y5 y6 y4
  | _ => dirtyDerivCore (rho y3) (rho y1 + a) (rho y2) y3 y1 y2 y6 y4 y5

private theorem sqrt_4_mul_sq_mul {y d : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  have h4y : (0 : ℝ) ≤ 4 * (y * y) := by positivity
  rw [Real.sqrt_mul h4y d, show (4 : ℝ) * (y * y) = (2 * y) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]

private theorem g4dDihX1_num_id (x1 x2 x3 x4 x5 x6 : ℝ) :
    2 * (deltaX4 x1 x2 x3 x4 x5 x6 * deltaX x1 x2 x3 x4 x5 x6 +
        x1 * deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX1 x1 x2 x3 x4 x5 x6 -
        2 * x1 * deltaX x1 x2 x3 x4 x5 x6 * (-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6)) =
      -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) * (upsX x1 x2 x6 * upsX x1 x3 x5) +
      deltaX4 x1 x2 x3 x4 x5 x6 *
        ((x2 + x6 - x1) * upsX x1 x3 x5 + (x3 + x5 - x1) * upsX x1 x2 x6) := by
  have h1 : upsX x1 x2 x6 * upsX x1 x3 x5 =
      4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := by
    unfold upsX deltaX deltaX4; ring
  have h2 : 2 * deltaX x1 x2 x3 x4 x5 x6 + 2 * x1 * g4dDX1 x1 x2 x3 x4 x5 x6 +
      (-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) * deltaX4 x1 x2 x3 x4 x5 x6 =
      (x2 + x6 - x1) * upsX x1 x3 x5 + (x3 + x5 - x1) * upsX x1 x2 x6 := by
    unfold deltaX deltaX4 g4dDX1 upsX; ring
  linear_combination (-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) * h1 + deltaX4 x1 x2 x3 x4 x5 x6 * h2

private theorem g4dDDihY1_eq_g1 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    g4dDDihY1 y1 y2 y3 y4 y5 y6 =
      (-(-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6) +
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * (upsX (y1 * y1) (y2 * y2) (y6 * y6))⁻¹ +
           (y3 * y3 + y5 * y5 - y1 * y1) * (upsX (y1 * y1) (y3 * y3) (y5 * y5))⁻¹)) *
      (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))⁻¹ := by
  unfold g4dDDihY1 g4dDihX1
  have hΔ : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := hd
  rw [sqrt_4_mul_sq_mul hy1]
  set sD := Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  set u1 := upsX (y1 * y1) (y2 * y2) (y6 * y6)
  set u2 := upsX (y1 * y1) (y3 * y3) (y5 * y5)
  have hsD : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hΔ)
  have hu1 : u1 ≠ 0 := ne_of_gt hu126
  have hu2 : u2 ≠ 0 := ne_of_gt hu135
  have hy1ne : y1 ≠ 0 := ne_of_gt hy1
  have hden : 2 * y1 * sD * (u1 * u2) ≠ 0 := by positivity
  unfold deltaY
  apply mul_right_cancel₀ hden
  have hL : 2 * y1 * (2 * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) +
        y1 * y1 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          g4dDX1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
        2 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          (-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6)) /
      (2 * y1 * sD * (u1 * u2))) * (2 * y1 * sD * (u1 * u2)) =
      2 * y1 * (2 * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) +
        y1 * y1 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          g4dDX1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
        2 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          (-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6))) := by
    rw [mul_assoc, div_mul_cancel₀ _ hden]
  have hR : (-(-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6) +
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u1⁻¹ + (y3 * y3 + y5 * y5 - y1 * y1) * u2⁻¹)) *
      sD⁻¹ * (2 * y1 * sD * (u1 * u2)) =
      2 * y1 * (-(-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6) * (u1 *
        u2) +
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u2 + (y3 * y3 + y5 * y5 - y1 * y1) * u1)) := by
    have hs : sD⁻¹ * sD = 1 := inv_mul_cancel₀ hsD
    have h1 : u1⁻¹ * u1 = 1 := inv_mul_cancel₀ hu1
    have h2 : u2⁻¹ * u2 = 1 := inv_mul_cancel₀ hu2
    linear_combination
      ((-(-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6) +
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u1⁻¹ + (y3 * y3 + y5 * y5 - y1 * y1) * u2⁻¹)) *
        (2 * y1 * (u1 * u2))) * hs +
      (2 * y1 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        (y2 * y2 + y6 * y6 - y1 * y1) * u2) * h1 +
      (2 * y1 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        (y3 * y3 + y5 * y5 - y1 * y1) * u1) * h2
  rw [hL, hR]
  exact congrArg (2 * y1 * ·) (g4dDihX1_num_id (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6
    * y6))

private theorem g4dDihX3_num_id (x1 x2 x3 x4 x5 x6 : ℝ) :
    -2 * x2 * g4dDX2 x2 x3 x1 x5 x6 x4 =
      -(x2 - x3 + x4) * upsX x1 x2 x6 + deltaX4 x2 x3 x1 x5 x6 x4 * (x2 + x6 - x1) := by
  unfold deltaX4 g4dDX2 upsX; ring

private theorem g4dDihX2_num_id (x1 x2 x3 x4 x5 x6 : ℝ) :
    -2 * x3 * g4dDX3 x3 x1 x2 x6 x4 x5 =
      -(x3 - x2 + x4) * upsX x1 x3 x5 + deltaX4 x3 x1 x2 x6 x4 x5 * (x3 + x5 - x1) := by
  unfold deltaX4 g4dDX3 upsX; ring

private theorem g4dDDihY3_rot_eq_g2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy2 : 0 < y2) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    g4dDDihY3 y2 y3 y1 y5 y6 y4 =
      ((y1 * y2⁻¹) * (-(y2 * y2 - y3 * y3 + y4 * y4) +
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * (upsX (y1 * y1) (y2 * y2) (y6 * y6))⁻¹))) *
      (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))⁻¹ := by
  unfold g4dDDihY3 g4dDihX3
  have hsym : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) =
      deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  have husym : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
    unfold upsX; ring
  rw [hsym, husym, sqrt_4_mul_sq_mul hy2]
  set sD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
  set u1 := upsX (y1 * y1) (y2 * y2) (y6 * y6)
  have hsD : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hu1 : u1 ≠ 0 := ne_of_gt hu126
  have hy2ne : y2 ≠ 0 := ne_of_gt hy2
  have hden : 2 * y2 * sD * u1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hden
  have hL : 2 * y1 * (-2 * (y2 * y2) * g4dDX2 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4
    * y4) /
      (2 * y2 * sD * u1)) * (2 * y2 * sD * u1) =
      2 * y1 * (-2 * (y2 * y2) * g4dDX2 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4))
        := by
    rw [mul_assoc, div_mul_cancel₀ _ hden]
  have hR : ((y1 * y2⁻¹) * (-(y2 * y2 - y3 * y3 + y4 * y4) +
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u1⁻¹))) * sD⁻¹ * (2 * y2 * sD * u1) =
      2 * y1 * (-(y2 * y2 - y3 * y3 + y4 * y4) * u1 +
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) * (y2 * y2 + y6 * y6 -
          y1 * y1)) := by
    have hs : sD⁻¹ * sD = 1 := inv_mul_cancel₀ hsD
    have h1 : u1⁻¹ * u1 = 1 := inv_mul_cancel₀ hu1
    have hy : y2⁻¹ * y2 = 1 := inv_mul_cancel₀ hy2ne
    linear_combination
      (((y1 * y2⁻¹) * (-(y2 * y2 - y3 * y3 + y4 * y4) +
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u1⁻¹))) * (2 * y2 * u1)) * hs +
      (2 * y1 * (-(y2 * y2 - y3 * y3 + y4 * y4) +
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u1⁻¹)) * u1) * hy +
      (2 * y1 * deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) *
        (y2 * y2 + y6 * y6 - y1 * y1)) * h1
  rw [hL, hR]
  exact congrArg (2 * y1 * ·) (g4dDihX3_num_id (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6
    * y6))

private theorem g4dDDihY2_rot_eq_g3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    g4dDDihY2 y3 y1 y2 y6 y4 y5 =
      ((y1 * y3⁻¹) * (-(y3 * y3 - y2 * y2 + y4 * y4) +
        deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) *
          ((y3 * y3 + y5 * y5 - y1 * y1) * (upsX (y1 * y1) (y3 * y3) (y5 * y5))⁻¹))) *
      (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))⁻¹ := by
  unfold g4dDDihY2 g4dDihX2
  have hsym : deltaX (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) =
      deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  have husym : upsX (y3 * y3) (y1 * y1) (y5 * y5) = upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
    unfold upsX; ring
  rw [hsym, husym, sqrt_4_mul_sq_mul hy3]
  set sD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
  set u2 := upsX (y1 * y1) (y3 * y3) (y5 * y5)
  have hsD : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hu2 : u2 ≠ 0 := ne_of_gt hu135
  have hy3ne : y3 ≠ 0 := ne_of_gt hy3
  have hden : 2 * y3 * sD * u2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hden
  have hL : 2 * y1 * (-2 * (y3 * y3) * g4dDX3 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5
    * y5) /
      (2 * y3 * sD * u2)) * (2 * y3 * sD * u2) =
      2 * y1 * (-2 * (y3 * y3) * g4dDX3 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5))
        := by
    rw [mul_assoc, div_mul_cancel₀ _ hden]
  have hR : ((y1 * y3⁻¹) * (-(y3 * y3 - y2 * y2 + y4 * y4) +
        deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) *
          ((y3 * y3 + y5 * y5 - y1 * y1) * u2⁻¹))) * sD⁻¹ * (2 * y3 * sD * u2) =
      2 * y1 * (-(y3 * y3 - y2 * y2 + y4 * y4) * u2 +
        deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) * (y3 * y3 + y5 * y5 -
          y1 * y1)) := by
    have hs : sD⁻¹ * sD = 1 := inv_mul_cancel₀ hsD
    have h2 : u2⁻¹ * u2 = 1 := inv_mul_cancel₀ hu2
    have hy : y3⁻¹ * y3 = 1 := inv_mul_cancel₀ hy3ne
    linear_combination
      (((y1 * y3⁻¹) * (-(y3 * y3 - y2 * y2 + y4 * y4) +
        deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) *
          ((y3 * y3 + y5 * y5 - y1 * y1) * u2⁻¹))) * (2 * y3 * u2)) * hs +
      (2 * y1 * (-(y3 * y3 - y2 * y2 + y4 * y4) +
        deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) *
          ((y3 * y3 + y5 * y5 - y1 * y1) * u2⁻¹)) * u2) * hy +
      (2 * y1 * deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) *
        (y3 * y3 + y5 * y5 - y1 * y1)) * h2
  rw [hL, hR]
  exact congrArg (2 * y1 * ·) (g4dDihX2_num_id (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6
    * y6))

/-- Direct `HasDerivAt` for `y1`-slot of `(rho y1 + a1)*dih1 + (rho y2 + a2)*dih2 + (rho y3 +
a3)*dih3 - (pi+sol0)`. -/
theorem taumWeighted_hasDerivAt_y1 (a1 a2 a3 y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    HasDerivAt
      (fun q => (rho q + a1) * dihY q y2 y3 y4 y5 y6 +
        (rho y2 + a2) * dihY y2 y3 q y5 y6 y4 +
        (rho y3 + a3) * dihY y3 q y2 y6 y4 y5 - (Real.pi + sol0))
      (dirtyDerivCore (rho y1 + a1) (rho y2 + a2) (rho y3 + a3) y1 y2 y3 y4 y5 y6) y1 := by
  have hd2 : 0 < deltaY y2 y3 y1 y5 y6 y4 := by
    have : deltaY y2 y3 y1 y5 y6 y4 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have hd3 : 0 < deltaY y3 y1 y2 y6 y4 y5 := by
    have : deltaY y3 y1 y2 y6 y4 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have h1 := dihY_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 := dihY_hasDerivAt_y3 y2 y3 y1 y5 y6 y4 hy2 hd2
  have h3 := dihY_hasDerivAt_y2 y3 y1 y2 y6 y4 y5 hy3 hd3
  have hr : HasDerivAt (fun q => rho q + a1) ((25 / 13 : ℝ) * const1) y1 :=
    ((rho_hasDerivAt y1).add (hasDerivAt_const (x := y1) a1)).congr_deriv (by ring)
  have hsum := (((hr.mul h1).add (h2.const_mul (rho y2 + a2))).add
    (h3.const_mul (rho y3 + a3))).sub (hasDerivAt_const (x := y1) (Real.pi + sol0))
  refine hsum.congr_deriv ?_
  rw [g4dDDihY1_eq_g1 hy1 hd hu126 hu135,
      g4dDDihY3_rot_eq_g2 hy2 hd hu126,
      g4dDDihY2_rot_eq_g3 hy3 hd hu135]
  unfold dirtyDerivCore
  ring

private theorem taumCombo_eq_weighted (a y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 + a * dihY y1 y2 y3 y4 y5 y6 =
      (rho y1 + a) * dihY y1 y2 y3 y4 y5 y6 +
      (rho y2 + 0) * dihY y2 y3 y1 y5 y6 y4 +
      (rho y3 + 0) * dihY y3 y1 y2 y6 y4 y5 - (Real.pi + sol0) := by
  rw [taum_eq_rhoDih]; ring

theorem taumCombo_hasDerivAt_y1_alg (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    HasDerivAt (fun q => taum q y2 y3 y4 y5 y6 + a * dihY q y2 y3 y4 y5 y6)
      (dirtyDerivSlot 0 a y1 y2 y3 y4 y5 y6) y1 := by
  have h := taumWeighted_hasDerivAt_y1 a 0 0 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd hu126 hu135
  have hfun : (fun q => (rho q + a) * dihY q y2 y3 y4 y5 y6 +
        (rho y2 + 0) * dihY y2 y3 q y5 y6 y4 +
        (rho y3 + 0) * dihY y3 q y2 y6 y4 y5 - (Real.pi + sol0)) =
      (fun q => taum q y2 y3 y4 y5 y6 + a * dihY q y2 y3 y4 y5 y6) := by
    funext q; exact (taumCombo_eq_weighted a q y2 y3 y4 y5 y6).symm
  rw [hfun] at h
  change HasDerivAt _ (dirtyDerivCore (rho y1 + a) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6) y1
  simpa only [add_zero] using h

theorem taumCombo_hasDerivAt_y2_alg (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu234 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    HasDerivAt (fun q => taum y1 q y3 y4 y5 y6 + a * dihY y1 q y3 y4 y5 y6)
      (dirtyDerivSlot 1 a y1 y2 y3 y4 y5 y6) y2 := by
  have hd' : 0 < deltaY y2 y3 y1 y5 y6 y4 := by
    have : deltaY y2 y3 y1 y5 y6 y4 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have hu216 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6) := by
    have : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
      unfold upsX
      ring
    rwa [this]
  have h := taumWeighted_hasDerivAt_y1 0 0 a y2 y3 y1 y5 y6 y4 hy2 hy3 hy1 hd' hu234 hu216
  have hfun : (fun q => (rho q + 0) * dihY q y3 y1 y5 y6 y4 +
        (rho y3 + 0) * dihY y3 y1 q y6 y4 y5 +
        (rho y1 + a) * dihY y1 q y3 y4 y5 y6 - (Real.pi + sol0)) =
      (fun q => taum y1 q y3 y4 y5 y6 + a * dihY y1 q y3 y4 y5 y6) := by
    funext q; rw [taum_eq_rhoDih]; ring
  rw [hfun] at h
  change HasDerivAt _ (dirtyDerivCore (rho y2) (rho y3) (rho y1 + a) y2 y3 y1 y5 y6 y4) y2
  simpa only [add_zero] using h

theorem taumCombo_hasDerivAt_y3_alg (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu234 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    HasDerivAt (fun q => taum y1 y2 q y4 y5 y6 + a * dihY y1 y2 q y4 y5 y6)
      (dirtyDerivSlot 2 a y1 y2 y3 y4 y5 y6) y3 := by
  have hd' : 0 < deltaY y3 y1 y2 y6 y4 y5 := by
    have : deltaY y3 y1 y2 y6 y4 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have hu315 : 0 < upsX (y3 * y3) (y1 * y1) (y5 * y5) := by
    have : upsX (y3 * y3) (y1 * y1) (y5 * y5) = upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
      unfold upsX
      ring
    rwa [this]
  have hu324 : 0 < upsX (y3 * y3) (y2 * y2) (y4 * y4) := by
    have : upsX (y3 * y3) (y2 * y2) (y4 * y4) = upsX (y2 * y2) (y3 * y3) (y4 * y4) := by
      unfold upsX
      ring
    rwa [this]
  have h := taumWeighted_hasDerivAt_y1 0 a 0 y3 y1 y2 y6 y4 y5 hy3 hy1 hy2 hd' hu315 hu324
  have hfun : (fun q => (rho q + 0) * dihY q y1 y2 y6 y4 y5 +
        (rho y1 + a) * dihY y1 y2 q y4 y5 y6 +
        (rho y2 + 0) * dihY y2 q y1 y5 y6 y4 - (Real.pi + sol0)) =
      (fun q => taum y1 y2 q y4 y5 y6 + a * dihY y1 y2 q y4 y5 y6) := by
    funext q; rw [taum_eq_rhoDih]; ring
  rw [hfun] at h
  change HasDerivAt _ (dirtyDerivCore (rho y3) (rho y1 + a) (rho y2) y3 y1 y2 y6 y4 y5) y3
  simpa only [add_zero] using h

/-- `y2`-slot monotonicity from `0 < dirtyDerivSlot 1`. -/
theorem taumCombo_monoOn_y2 (a y1 p q y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy3 : 0 < y3) (hp : 0 < p)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 c y3 y4 y5 y6 ∧
      0 < upsX (c * c) (y3 * y3) (y4 * y4) ∧ 0 < upsX (y1 * y1) (c * c) (y6 * y6))
    (hpos : ∀ c ∈ Set.Icc p q, 0 < dirtyDerivSlot 1 a y1 c y3 y4 y5 y6) :
    MonotoneOn (fun c => taum y1 c y3 y4 y5 y6 + a * dihY y1 c y3 y4 y5 y6) (Set.Icc p q) := by
  have hhd : ∀ c ∈ Set.Icc p q, HasDerivAt
      (fun t => taum y1 t y3 y4 y5 y6 + a * dihY y1 t y3 y4 y5 y6)
      (dirtyDerivSlot 1 a y1 c y3 y4 y5 y6) c := fun c hc => by
    obtain ⟨hd, hu1, hu2⟩ := hbox c hc
    exact taumCombo_hasDerivAt_y2_alg a y1 c y3 y4 y5 y6 hy1 (lt_of_lt_of_le hp hc.1) hy3 hd hu1 hu2
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
    (fun c hc => (hhd c hc).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact fun c hc => (hhd c (Set.Ioo_subset_Icc_self
      hc)).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro c hc; rw [(hhd c (Set.Ioo_subset_Icc_self hc)).deriv]; exact
      le_of_lt (hpos c (Set.Ioo_subset_Icc_self hc)))

/-- `y3`-slot monotonicity from `0 < dirtyDerivSlot 2`. -/
theorem taumCombo_monoOn_y3 (a y1 y2 p q y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hp : 0 < p)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 c y4 y5 y6 ∧
      0 < upsX (y1 * y1) (c * c) (y5 * y5) ∧ 0 < upsX (y2 * y2) (c * c) (y4 * y4))
    (hpos : ∀ c ∈ Set.Icc p q, 0 < dirtyDerivSlot 2 a y1 y2 c y4 y5 y6) :
    MonotoneOn (fun c => taum y1 y2 c y4 y5 y6 + a * dihY y1 y2 c y4 y5 y6) (Set.Icc p q) := by
  have hhd : ∀ c ∈ Set.Icc p q, HasDerivAt
      (fun t => taum y1 y2 t y4 y5 y6 + a * dihY y1 y2 t y4 y5 y6)
      (dirtyDerivSlot 2 a y1 y2 c y4 y5 y6) c := fun c hc => by
    obtain ⟨hd, hu1, hu2⟩ := hbox c hc
    exact taumCombo_hasDerivAt_y3_alg a y1 y2 c y4 y5 y6 hy1 hy2 (lt_of_lt_of_le hp hc.1) hd hu1 hu2
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
    (fun c hc => (hhd c hc).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact fun c hc => (hhd c (Set.Ioo_subset_Icc_self
      hc)).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro c hc; rw [(hhd c (Set.Ioo_subset_Icc_self hc)).deriv]; exact
      le_of_lt (hpos c (Set.Ioo_subset_Icc_self hc)))

/-- `y1`-slot monotonicity from `0 < dirtyDerivSlot 0`. -/
theorem taumCombo_monoOn_y1_alg (a p q y2 y3 y4 y5 y6 : ℝ)
    (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY c y2 y3 y4 y5 y6 ∧
      0 < upsX (c * c) (y2 * y2) (y6 * y6) ∧ 0 < upsX (c * c) (y3 * y3) (y5 * y5))
    (hpos : ∀ c ∈ Set.Icc p q, 0 < dirtyDerivSlot 0 a c y2 y3 y4 y5 y6) :
    MonotoneOn (fun c => taum c y2 y3 y4 y5 y6 + a * dihY c y2 y3 y4 y5 y6) (Set.Icc p q) := by
  have hhd : ∀ c ∈ Set.Icc p q, HasDerivAt
      (fun t => taum t y2 y3 y4 y5 y6 + a * dihY t y2 y3 y4 y5 y6)
      (dirtyDerivSlot 0 a c y2 y3 y4 y5 y6) c := fun c hc => by
    obtain ⟨hd, hu1, hu2⟩ := hbox c hc
    exact taumCombo_hasDerivAt_y1_alg a c y2 y3 y4 y5 y6 (lt_of_lt_of_le hp hc.1) hy2 hy3 hd hu1 hu2
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
    (fun c hc => (hhd c hc).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact fun c hc => (hhd c (Set.Ioo_subset_Icc_self
      hc)).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro c hc; rw [(hhd c (Set.Ioo_subset_Icc_self hc)).deriv]; exact
      le_of_lt (hpos c (Set.Ioo_subset_Icc_self hc)))

/-! ## 2. Analytic Bridge 2: Euler-Factored `taumCombo` Identity -/

/-- `2 * eulerA(y)` polynomial in `y1..y6` (matches `mkEulerTaumNodes` node 59). -/
noncomputable def twoEulerAY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y1 * (y2 * y3) * 2 +
    (y1 * (y2 * y2 + y3 * y3 - y4 * y4) + y2 * (y1 * y1 + y3 * y3 - y5 * y5) +
      y3 * (y1 * y1 + y2 * y2 - y6 * y6))

theorem twoEulerAY_eq (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) :
    twoEulerAY y1 y2 y3 y4 y5 y6 =
      2 * ea1_eulerAX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  unfold twoEulerAY ea1_eulerAX
  rw [Real.sqrt_mul_self hy1, Real.sqrt_mul_self hy2, Real.sqrt_mul_self hy3]
  ring

private theorem lp_atn2_xpos (a b : ℝ) (ha : 0 < a) : atn2 a b = Real.arctan (b / a) := by
  rw [atn2]
  split_ifs with h1 h2 h3
  · rfl
  · have hba : 0 < b / a := div_pos h2 ha
    rw [show a / b = (b / a)⁻¹ from by field_simp, Real.arctan_inv_of_pos hba]; ring
  · have hz : 0 < -(b / a) := by rw [neg_pos]; exact div_neg_of_neg_of_pos h3 ha
    have h1' : a / b = -(-(b / a))⁻¹ := by field_simp
    have h2' : b / a = -(-(b / a)) := by ring
    rw [h1', Real.arctan_neg, Real.arctan_inv_of_pos hz, h2', Real.arctan_neg]; ring
  · have hb0 : b = 0 := by linarith
    rw [hb0] at h1; simp at h1; linarith

theorem solY_eq_two_arctan_eulerA (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu3 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (he : 0 < twoEulerAY y1 y2 y3 y4 y5 y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    solY y1 y2 y3 y4 y5 y6 =
      Real.arctan (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹) * 2 :=
        by
  have he2 := twoEulerAY_eq y1 y2 y3 y4 y5 y6 (le_of_lt hy1) (le_of_lt hy2) (le_of_lt hy3)
  have heA : 0 < ea1_eulerAX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    linarith
  have hsol : solY y1 y2 y3 y4 y5 y6 =
      solX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
  rw [hsol, ea4_sol_x_sol_euler_x _ _ _ _ _ _ (mul_pos hy1 hy1) hu1 hu2 hu3 heA hd,
      ← he2, lp_atn2_xpos _ _ he, div_eq_mul_inv]
  unfold deltaY
  ring

theorem taumCombo_eq_eulerTaum (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu3 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (he : 0 < twoEulerAY y1 y2 y3 y4 y5 y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    taum y1 y2 y3 y4 y5 y6 + a * dihY y1 y2 y3 y4 y5 y6 =
      Real.arctan (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹) * 2 +
        (dihY y1 y2 y3 y4 y5 y6 * ((y1 - 2) * ((25 / 13 : ℝ) * const1) + a) +
         dihY y2 y3 y1 y5 y6 y4 * ((y2 - 2) * ((25 / 13 : ℝ) * const1)) +
         dihY y3 y1 y2 y6 y4 y5 * ((y3 - 2) * ((25 / 13 : ℝ) * const1))) - sol0 := by
  have hsol := solY_eq_two_arctan_eulerA y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hu1 hu2 hu3 he hd
  rw [taum_eq_rhoDih, rho_eq y1, rho_eq y2, rho_eq y3]
  have hsol_def : dihY y1 y2 y3 y4 y5 y6 + dihY y2 y3 y1 y5 y6 y4 + dihY y3 y1 y2 y6 y4 y5 - Real.pi
    =
      solY y1 y2 y3 y4 y5 y6 := rfl
  linarith

/-! ## 3. Analytic Bridge 3: Zero-`atan` Cosine Elimination (`-sin(L - pi/2)`) -/

/-- Exact cosine identity `cos(dihY y1..y6) = deltaX4 / (sqrt(u126) * sqrt(u135))`. -/
theorem cos_dihY_eq_d4_div_sqrt_ups (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    Real.cos (dihY y1 y2 y3 y4 y5 y6) =
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
        (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
         Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5))) := by
  rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 hd]
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  set Δ := deltaX x1 x2 x3 x4 x5 x6
  set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  set A := Real.sqrt (4 * x1 * Δ)
  have hx1 : 0 < x1 := by positivity
  have hΔ : 0 < Δ := hd
  have hApos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hAsq : A ^ 2 = 4 * x1 * Δ := Real.sq_sqrt (by positivity)
  have hcm : 4 * x1 * Δ + d4 ^ 2 = upsX x1 x2 x6 * upsX x1 x3 x5 := by
    unfold Δ d4 deltaX deltaX4 upsX; ring
  have hcos_atn : Real.cos (Real.pi / 2 + Real.arctan (-d4 * A⁻¹)) =
      -Real.sin (Real.arctan (-d4 * A⁻¹)) := by
    rw [add_comm, Real.cos_add_pi_div_two]
  rw [hcos_atn, Real.sin_arctan]
  have h1sq : 1 + (-d4 * A⁻¹) ^ 2 = (upsX x1 x2 x6 * upsX x1 x3 x5) / A ^ 2 := by
    field_simp [ne_of_gt hApos]
    rw [hAsq]; linarith
  rw [h1sq, Real.sqrt_div (mul_nonneg (le_of_lt hu126) (le_of_lt hu135)),
      Real.sqrt_sq (le_of_lt hApos), Real.sqrt_mul (le_of_lt hu126)]
  field_simp [ne_of_gt hApos, ne_of_gt (Real.sqrt_pos.mpr hu126), ne_of_gt (Real.sqrt_pos.mpr
    hu135)]

/-- Degree-11 odd Horner polynomial approximating `-sin(t)` (matches `mkCosElimNodes` verbatim). -/
noncomputable def negSinPoly11 (t : ℝ) : ℝ :=
  t * (-1 + t * t * (1 / 6 + t * t * (-1 / 120 + t * t *
    (1 / 5040 + t * t * (-1 / 362880 + t * t * (1 / 39916800))))))

private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ t, 0 ≤ t → 0 ≤ f t := by
  intro t ht
  have hmono : MonotoneOn f (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd s).deriv]; exact hnn s (le_of_lt (by rw [interior_Icc] at hs; exact
        hs.1)))
  exact le_trans hf0 (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

/-- Exact degree-11 Taylor remainder bound for `sin(t)` on ALL of `ℝ`:
`|(-sin t) - negSinPoly11 t| ≤ |t|^13 / 6227020800`. -/
theorem negSinPoly11_bound (t : ℝ) :
    |-Real.sin t - negSinPoly11 t| ≤ |t| ^ 13 / 6227020800 := by
  -- 13-step elementary derivative chain on `s ≥ 0`
  have h0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - Real.cos s := fun s _ => by linarith [Real.cos_le_one s]
  have h1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - Real.sin s :=
    nonneg_of_deriv_nonneg (by simp)
      (fun s => ((hasDerivAt_id s).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h0
  have h2 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_cos s).sub ((hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_pow 2
          s).div_const 2)))
        exact this.congr_deriv (by ring)) h1
  have h3 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const
          6))
        exact this.congr_deriv (by ring)) h2
  have h4 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
        exact this.congr_deriv (by ring)) h3
  have h5 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)
        exact this.congr_deriv (by ring)) h4
  have h6 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s (1 : ℝ)).sub
          ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
          ((hasDerivAt_pow 6 s).div_const 720))
        exact this.congr_deriv (by ring)) h5
  have h7 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_sin s).sub ((((hasDerivAt_id s).sub
          ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5 s).div_const 120)).sub
          ((hasDerivAt_pow 7 s).div_const 5040))
        exact this.congr_deriv (by ring)) h6
  have h8 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320) -
    Real.cos s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)).add
          ((hasDerivAt_pow 8 s).div_const 40320)).sub (Real.hasDerivAt_cos s)
        exact this.congr_deriv (by ring)) h7
  have h9 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880) -
    Real.sin s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040)).add
          ((hasDerivAt_pow 9 s).div_const 362880)).sub (Real.hasDerivAt_sin s)
        exact this.congr_deriv (by ring)) h8
  have h10 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 /
    40320 - s ^ 10 / 3628800) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_cos s).sub ((((((hasDerivAt_const s (1 : ℝ)).sub
          ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
          ((hasDerivAt_pow 6 s).div_const 720)).add ((hasDerivAt_pow 8 s).div_const 40320)).sub
          ((hasDerivAt_pow 10 s).div_const 3628800))
        exact this.congr_deriv (by ring)) h9
  have h11 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 /
    362880 - s ^ 11 / 39916800) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_sin s).sub ((((((hasDerivAt_id s).sub
          ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5 s).div_const 120)).sub
          ((hasDerivAt_pow 7 s).div_const 5040)).add ((hasDerivAt_pow 9 s).div_const 362880)).sub
          ((hasDerivAt_pow 11 s).div_const 39916800))
        exact this.congr_deriv (by ring)) h10
  have h12 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10
    / 3628800 + s ^ 12 / 479001600) - Real.cos s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)).add
          ((hasDerivAt_pow 8 s).div_const 40320)).sub ((hasDerivAt_pow 10 s).div_const 3628800)).add
          ((hasDerivAt_pow 12 s).div_const 479001600)).sub (Real.hasDerivAt_cos s)
        exact this.congr_deriv (by ring)) h11
  have h13 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880 - s ^
    11 / 39916800 + s ^ 13 / 6227020800) - Real.sin s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040)).add
          ((hasDerivAt_pow 9 s).div_const 362880)).sub ((hasDerivAt_pow 11 s).div_const
            39916800)).add
          ((hasDerivAt_pow 13 s).div_const 6227020800)).sub (Real.hasDerivAt_sin s)
        exact this.congr_deriv (by ring)) h12
  have hpos_case : ∀ s : ℝ, 0 ≤ s → |-Real.sin s - negSinPoly11 s| ≤ s ^ 13 / 6227020800 := by
    intro s hs
    have ha := h11 s hs
    have hb := h13 s hs
    have heq : negSinPoly11 s = -(s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880 - s ^
      11 / 39916800) := by
      unfold negSinPoly11; ring
    rw [heq, abs_le]
    have hnn : (0 : ℝ) ≤ s ^ 13 / 6227020800 := by positivity
    constructor <;> linarith
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]; exact hpos_case t ht
  · have hnt : 0 ≤ -t := by linarith
    rw [abs_of_neg (lt_of_not_ge ht)]
    have hodd : -Real.sin (-t) - negSinPoly11 (-t) = -(-Real.sin t - negSinPoly11 t) := by
      rw [Real.sin_neg]; unfold negSinPoly11; ring
    have h := hpos_case (-t) hnt
    rwa [hodd, abs_neg] at h

/-- **CosElim positive-dihedral bridge**: proves `L < dihY y1..y6` from the 0-`atan`
`-sin(L - pi/2)` polynomial inequality. -/
theorem dihY_gt_of_cosElim {y1 y2 y3 y4 y5 y6 L rem : ℝ}
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hL0 : 0 ≤ L) (hLpi : L ≤ Real.pi)
    (hrem : |L - Real.pi / 2| ^ 13 / 6227020800 ≤ rem)
    (hcert : 0 < (negSinPoly11 (L - Real.pi / 2) - rem) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
       Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5))) -
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    L < dihY y1 y2 y3 y4 y5 y6 := by
  have hcosL : Real.cos L = -Real.sin (L - Real.pi / 2) := by
    have h := Real.sin_sub_pi_div_two L
    linarith
  have hbd := negSinPoly11_bound (L - Real.pi / 2)
  have hcos_ge : negSinPoly11 (L - Real.pi / 2) - rem ≤ Real.cos L := by
    rw [hcosL]; linarith [(abs_le.mp hbd).1]
  have hsu_pos : 0 < Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
      Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5)) :=
    mul_pos (Real.sqrt_pos.mpr hu126) (Real.sqrt_pos.mpr hu135)
  have hcos_dih_lt : Real.cos (dihY y1 y2 y3 y4 y5 y6) < Real.cos L := by
    rw [cos_dihY_eq_d4_div_sqrt_ups y1 y2 y3 y4 y5 y6 hy1 hd hu126 hu135, div_lt_iff₀ hsu_pos]
    nlinarith
  have hdih_mem : dihY y1 y2 y3 y4 y5 y6 ∈ Set.Icc 0 Real.pi := by
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 hd]
    have h1 := Real.neg_pi_div_two_lt_arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5
      * y5) (y6 * y6)) *
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 *
        y6)))⁻¹)
    have h2 := Real.arctan_lt_pi_div_two (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 *
      y5) (y6 * y6)) *
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 *
        y6)))⁻¹)
    exact ⟨by linarith, by linarith⟩
  by_contra hle
  push Not at hle
  have := Real.strictAntiOn_cos.antitoneOn hdih_mem ⟨hL0, hLpi⟩ hle
  linarith

/-- **CosElim negative-dihedral bridge**: proves `dihY y1..y6 < L` from the 0-`atan`
`-sin(L - pi/2)` polynomial inequality. -/
theorem dihY_lt_of_cosElim {y1 y2 y3 y4 y5 y6 L rem : ℝ}
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hL0 : 0 ≤ L) (hLpi : L ≤ Real.pi)
    (hrem : |L - Real.pi / 2| ^ 13 / 6227020800 ≤ rem)
    (hcert : 0 < deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
      (negSinPoly11 (L - Real.pi / 2) + rem) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
       Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5)))) :
    dihY y1 y2 y3 y4 y5 y6 < L := by
  have hcosL : Real.cos L = -Real.sin (L - Real.pi / 2) := by
    have h := Real.sin_sub_pi_div_two L; linarith
  have hbd := negSinPoly11_bound (L - Real.pi / 2)
  have hcos_le : Real.cos L ≤ negSinPoly11 (L - Real.pi / 2) + rem := by
    rw [hcosL]; linarith [(abs_le.mp hbd).2]
  have hsu_pos : 0 < Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
      Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5)) :=
    mul_pos (Real.sqrt_pos.mpr hu126) (Real.sqrt_pos.mpr hu135)
  have hcos_lt : Real.cos L < Real.cos (dihY y1 y2 y3 y4 y5 y6) := by
    rw [cos_dihY_eq_d4_div_sqrt_ups y1 y2 y3 y4 y5 y6 hy1 hd hu126 hu135, lt_div_iff₀ hsu_pos]
    nlinarith
  have hdih_mem : dihY y1 y2 y3 y4 y5 y6 ∈ Set.Icc 0 Real.pi := by
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 hd]
    have h1 := Real.neg_pi_div_two_lt_arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5
      * y5) (y6 * y6)) *
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 *
        y6)))⁻¹)
    have h2 := Real.arctan_lt_pi_div_two (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 *
      y5) (y6 * y6)) *
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 *
        y6)))⁻¹)
    exact ⟨by linarith, by linarith⟩
  by_contra hle
  push Not at hle
  have := Real.strictAntiOn_cos.antitoneOn ⟨hL0, hLpi⟩ hdih_mem hle
  linarith

/-! ## 4. Analytic Bridge 4: Elementary Exp-Concavity Lemma (W1–W3 Ready!) -/

/-- **Exp-Concavity Unimodality Lemma**: if `g''(t) - α * g'(t) ≤ 0` on `(a, b)`,
then `min (g a) (g b) ≤ g t` for all `t ∈ [a, b]`. -/
theorem min_at_endpoints_of_exp_concave {g g' g'' : ℝ → ℝ} {a b α : ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hexp : ∀ t ∈ Set.Ioo a b, g'' t - α * g' t ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    min (g a) (g b) ≤ g t := by
  set h : ℝ → ℝ := fun s => Real.exp (-α * s) * g' s
  have hh : ∀ s ∈ Set.Icc a b, HasDerivAt h (Real.exp (-α * s) * (g'' s - α * g' s)) s := by
    intro s hs
    have he : HasDerivAt (fun r => Real.exp (-α * r)) (Real.exp (-α * s) * (-α)) s := by
      have hlin : HasDerivAt (fun r => -α * r) (-α) s := by
        simpa using (hasDerivAt_id s).const_mul (-α)
      exact (Real.hasDerivAt_exp (-α * s)).comp s hlin
    exact (he.mul (hg' s hs)).congr_deriv (by ring)
  have hanti : AntitoneOn h (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s hs => (hh s hs).continuousAt.continuousWithinAt)
      (by rw [interior_Icc]; exact fun s hs => (hh s (Set.Ioo_subset_Icc_self
        hs)).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro s hs; rw [(hh s (Set.Ioo_subset_Icc_self hs)).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (hexp s hs))
  by_contra hlt
  push Not at hlt
  have hta : g t < g a := lt_of_lt_of_le hlt (min_le_left _ _)
  have htb : g t < g b := lt_of_lt_of_le hlt (min_le_right _ _)
  have hat : a < t := lt_of_le_of_ne ht.1 (fun he => by subst he; linarith)
  have htb_lt : t < b := lt_of_le_of_ne ht.2 (fun he => by subst he; linarith)
  have hcont : ContinuousOn g (Set.Icc a b) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Icc a b) := fun s hs => (hg s
    hs).differentiableAt.differentiableWithinAt
  obtain ⟨c1, hc1, hs1⟩ := exists_deriv_eq_slope g hat
    (hcont.mono (Set.Icc_subset_Icc_right ht.2))
    (hdiff.mono (Set.Subset.trans Set.Ioo_subset_Icc_self (Set.Icc_subset_Icc_right ht.2)))
  obtain ⟨c2, hc2, hs2⟩ := exists_deriv_eq_slope g htb_lt
    (hcont.mono (Set.Icc_subset_Icc_left ht.1))
    (hdiff.mono (Set.Subset.trans Set.Ioo_subset_Icc_self (Set.Icc_subset_Icc_left ht.1)))
  have hc1m : c1 ∈ Set.Icc a b := ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) ht.2⟩
  have hc2m : c2 ∈ Set.Icc a b := ⟨le_trans ht.1 (le_of_lt hc2.1), le_of_lt hc2.2⟩
  rw [(hg c1 hc1m).deriv] at hs1
  rw [(hg c2 hc2m).deriv] at hs2
  have hg1 : g' c1 < 0 := by rw [hs1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hg2 : 0 < g' c2 := by rw [hs2]; exact div_pos (by linarith) (by linarith)
  have hh1 : h c1 < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hg1
  have hh2 : 0 < h c2 := mul_pos (Real.exp_pos _) hg2
  have hle := hanti hc1m hc2m (le_of_lt (lt_trans hc1.2 hc2.1))
  linarith

/-! ## 5. Compositional `FoldI evalLpFunI` Invariants & Block Folds -/

/-- The evaluated prelude stores the edge coordinates and their specified arithmetic
expressions. -/
structure LpPreludeInv (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop where
  hlen : 24 ≤ acc.length
  hy : ∀ i : Fin 6, idxGetG acc i.val = some (fun x => x i)
  hx : ∀ i : Fin 6, idxGetG acc (6 + i.val) = some (fun x => x i * x i)
  hc0 : idxGetG acc 12 = some (fun _ => (0 : ℝ))
  hc1 : idxGetG acc 13 = some (fun _ => (1 : ℝ))
  hc2 : idxGetG acc 14 = some (fun _ => (2 : ℝ))
  hc3 : idxGetG acc 15 = some (fun _ => (3 : ℝ))
  hc4 : idxGetG acc 16 = some (fun _ => (4 : ℝ))
  hPi2 : idxGetG acc 17 = some (fun _ => Real.pi / 2)
  hPi4 : idxGetG acc 18 = some (fun _ => Real.pi / 4)
  hPi : idxGetG acc 19 = some (fun _ => Real.pi)
  hSol0 : idxGetG acc 20 = some (fun _ => sol0)
  hConst1 : idxGetG acc 21 = some (fun _ => const1)
  hRhoSlope : idxGetG acc 22 = some (fun _ => (25 / 13 : ℝ) * const1)
  hSqrt8 : idxGetG acc 23 = some (fun _ => Real.sqrt 8)

theorem LpPreludeInv.append {acc : List ((Fin 6 → ℝ) → ℝ)} (h : LpPreludeInv acc)
    (more : List ((Fin 6 → ℝ) → ℝ)) : LpPreludeInv (more ++ acc) := by
  have hl : 24 ≤ acc.length := h.hlen
  refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [idxGetG_append more acc i.val (by omega)]; exact h.hy i
  · intro i; rw [idxGetG_append more acc (6 + i.val) (by omega)]; exact h.hx i
  · rw [idxGetG_append more acc 12 (by omega)]; exact h.hc0
  · rw [idxGetG_append more acc 13 (by omega)]; exact h.hc1
  · rw [idxGetG_append more acc 14 (by omega)]; exact h.hc2
  · rw [idxGetG_append more acc 15 (by omega)]; exact h.hc3
  · rw [idxGetG_append more acc 16 (by omega)]; exact h.hc4
  · rw [idxGetG_append more acc 17 (by omega)]; exact h.hPi2
  · rw [idxGetG_append more acc 18 (by omega)]; exact h.hPi4
  · rw [idxGetG_append more acc 19 (by omega)]; exact h.hPi
  · rw [idxGetG_append more acc 20 (by omega)]; exact h.hSol0
  · rw [idxGetG_append more acc 21 (by omega)]; exact h.hConst1
  · rw [idxGetG_append more acc 22 (by omega)]; exact h.hRhoSlope
  · rw [idxGetG_append more acc 23 (by omega)]; exact h.hSqrt8

theorem some_eq_some_of_fun_lp {α β : Type} {f g : α → β} (h : ∀ x, f x = g x) :
    some f = some g := congrArg some (funext h)

theorem fold_lpPreludeNodes :
    ∃ acc0 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI lpPreludeNodes [] = some acc0 ∧
      acc0.length = 24 ∧ LpPreludeInv acc0 := by
  unfold lpPreludeNodes mk2 mkc mk7
  dsimp only [FoldI, evalLpFunI, evalLpFun, idxGetG, nthOptG, List.length_cons, List.length_nil]
  refine ⟨_, rfl, rfl, ?_⟩
  have hq0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by norm_num [qrToQ_def]
  have hq1 : (qrToQ ⟨1, 0⟩ : ℝ) = 1 := by norm_num [qrToQ_def]
  have hq2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by norm_num [qrToQ_def]
  have hq3 : (qrToQ ⟨3, 0⟩ : ℝ) = 3 := by norm_num [qrToQ_def]
  have hq4 : (qrToQ ⟨4, 0⟩ : ℝ) = 4 := by norm_num [qrToQ_def]
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · simp [idxGetG, nthOptG, hq0]
  · simp [idxGetG, nthOptG, hq1]
  · simp [idxGetG, nthOptG, hq2]
  · simp [idxGetG, nthOptG, hq3]
  · simp [idxGetG, nthOptG, hq4]

theorem fin6_0 (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl
theorem fin6_1 (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl
theorem fin6_2 (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl
theorem fin6_3 (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl
theorem fin6_4 (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl
theorem fin6_5 (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl

/-- The evaluated prelude and its discriminant extension store the corresponding real functions. -/
structure LpDeltaInv (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop extends LpPreludeInv acc where
  hlen51 : 51 ≤ acc.length
  ha1 : idxGetG acc 25 = some (fun x => x 1 * x 1 + x 2 * x 2 - x 3 * x 3)
  ha2 : idxGetG acc 29 = some (fun x => x 0 * x 0 + x 2 * x 2 - x 4 * x 4)
  ha3 : idxGetG acc 33 = some (fun x => x 0 * x 0 + x 1 * x 1 - x 5 * x 5)
  hsqrtD : idxGetG acc 45 = some (fun x => Real.sqrt (deltaXY x))
  hS : idxGetG acc 49 = some sumX
  h2SqrtD : idxGetG acc 50 = some (fun x => Real.sqrt (deltaXY x) * 2)

theorem LpDeltaInv.append {acc : List ((Fin 6 → ℝ) → ℝ)} (h : LpDeltaInv acc)
    (more : List ((Fin 6 → ℝ) → ℝ)) : LpDeltaInv (more ++ acc) := by
  have hl : 51 ≤ acc.length := h.hlen51
  refine ⟨h.toLpPreludeInv.append more, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [idxGetG_append more acc 25 (by omega)]; exact h.ha1
  · rw [idxGetG_append more acc 29 (by omega)]; exact h.ha2
  · rw [idxGetG_append more acc 33 (by omega)]; exact h.ha3
  · rw [idxGetG_append more acc 45 (by omega)]; exact h.hsqrtD
  · rw [idxGetG_append more acc 49 (by omega)]; exact h.hS
  · rw [idxGetG_append more acc 50 (by omega)]; exact h.h2SqrtD

theorem opaque_fn (f : (Fin 6 → ℝ) → ℝ) : ∃ g : (Fin 6 → ℝ) → ℝ, g = f := ⟨f, rfl⟩

/-- Helper: looking up index `base + q.length` at head of `m ++ acc` where `m = f :: q`. -/
theorem get_head_lp (f : (Fin 6 → ℝ) → ℝ) (q acc : List ((Fin 6 → ℝ) → ℝ))
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = f :: q := by rfl) :
    idxGetG (m ++ acc) (acc.length + q.length) = some f := by
  subst hm
  have heq : acc.length + q.length = (q ++ acc).length := by simp; omega
  rw [List.cons_append, heq]; exact idxGetG_cons_top f (q ++ acc)

theorem get_in_m_lp (p q acc : List ((Fin 6 → ℝ) → ℝ)) (f : (Fin 6 → ℝ) → ℝ)
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = p ++ f :: q := by rfl) :
    idxGetG (m ++ acc) (acc.length + q.length) = some f := by
  subst hm
  rw [List.append_assoc, List.cons_append,
      idxGetG_append p (f :: (q ++ acc)) (acc.length + q.length) (by simp; omega)]
  have heq : acc.length + q.length = (q ++ acc).length := by simp; omega
  rw [heq]; exact idxGetG_cons_top f (q ++ acc)

private theorem fold_lpDeltaInitial (accP : List ((Fin 6 → ℝ) → ℝ))
    (hlenP : accP.length = 24) (hinvP : LpPreludeInv accP)
    (X0 X1 X2 X3 X4 X5 : (Fin 6 → ℝ) → ℝ)
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 : (Fin 6 → ℝ) → ℝ)
    (hx0 : idxGetG accP 6 = some X0)
    (hx1 : idxGetG accP 7 = some X1)
    (hx2 : idxGetG accP 8 = some X2)
    (hx3 : idxGetG accP 9 = some X3)
    (hx4 : idxGetG accP 10 = some X4)
    (hx5 : idxGetG accP 11 = some X5)
    (h_n0 : n0 = fun x => X1 x + X2 x)
    (h_n1 : n1 = fun x => n0 x - X3 x)
    (h_n2 : n2 = fun x => n1 x * n1 x)
    (h_n3 : n3 = fun x => X0 x * n2 x)
    (h_n4 : n4 = fun x => X0 x + X2 x)
    (h_n5 : n5 = fun x => n4 x - X4 x)
    (h_n6 : n6 = fun x => n5 x * n5 x)
    (h_n7 : n7 = fun x => X1 x * n6 x)
    (h_n8 : n8 = fun x => X0 x + X1 x)
    (h_n9 : n9 = fun x => n8 x - X5 x)
    (h_n10 : n10 = fun x => n9 x * n9 x)
    (h_n11 : n11 = fun x => X2 x * n10 x)
    (h_n12 : n12 = fun x => X0 x * 4)
    (h_n13 : n13 = fun x => X1 x * X2 x)
    (h_n14 : n14 = fun x => n12 x * n13 x) :
    FoldI evalLpFunI [
      mk2 2 7 8, mk2 3 24 9, mk2 4 25 25, mk2 4 6 26,
      mk2 2 6 8, mk2 3 28 10, mk2 4 29 29, mk2 4 7 30,
      mk2 2 6 7, mk2 3 32 11, mk2 4 33 33, mk2 4 8 34,
      mk2 4 6 16, mk2 4 7 8, mk2 4 36 37] accP =
      some ([n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) := by
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 24 →
      idxGetG (m ++ accP) idx = idxGetG accP idx := fun m idx hi =>
    idxGetG_append m accP idx (by omega)
  have get_x0 : ∀ m, idxGetG (m ++ accP) 6 = some X0 := fun m => by rw [get_old m 6 (by omega), hx0]
  have get_x1 : ∀ m, idxGetG (m ++ accP) 7 = some X1 := fun m => by rw [get_old m 7 (by omega), hx1]
  have get_x2 : ∀ m, idxGetG (m ++ accP) 8 = some X2 := fun m => by rw [get_old m 8 (by omega), hx2]
  have get_x3 : ∀ m, idxGetG (m ++ accP) 9 = some X3 := fun m => by rw [get_old m 9 (by omega), hx3]
  have get_x4 : ∀ m, idxGetG (m ++ accP) 10 = some X4 := fun m => by rw [get_old m 10 (by omega),
    hx4]
  have get_x5 : ∀ m, idxGetG (m ++ accP) 11 = some X5 := fun m => by rw [get_old m 11 (by omega),
    hx5]
  have s0 : evalLpFunI accP (mk2 2 7 8) = some n0 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [hx1, hx2, h_n0]
  have s1 : evalLpFunI ([n0] ++ accP) (mk2 3 24 9) = some n1 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 24 = accP.length + [].length from by simp [hlenP], get_head_lp n0 [] accP, get_x3,
      h_n1]
  have s2 : evalLpFunI ([n1, n0] ++ accP) (mk2 4 25 25) = some n2 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 25 = accP.length + [n0].length from by simp [hlenP], get_head_lp n1 _ accP, h_n2]
  have s3 : evalLpFunI ([n2, n1, n0] ++ accP) (mk2 4 6 26) = some n3 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [get_x0, show 26 = accP.length + [n1, n0].length from by simp [hlenP], get_head_lp n2 _ accP,
      h_n3]
  have s4 : evalLpFunI ([n3, n2, n1, n0] ++ accP) (mk2 2 6 8) = some n4 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x0, get_x2, h_n4]
  have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ accP) (mk2 3 28 10) = some n5 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 28 = accP.length + [n3, n2, n1, n0].length from by simp [hlenP], get_head_lp n4 _ accP,
      get_x4, h_n5]
  have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 29 29) = some n6 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 29 = accP.length + [n4, n3, n2, n1, n0].length from by simp [hlenP], get_head_lp n5 _
      accP, h_n6]
  have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 7 30) = some n7 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [get_x1, show 30 = accP.length + [n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
      get_head_lp n6 _ accP, h_n7]
  have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 2 6 7) = some n8 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x0, get_x1, h_n8]
  have s9 : evalLpFunI ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 3 32 11) = some n9 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 32 = accP.length + [n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
      get_head_lp n8 _ accP, get_x5, h_n9]
  have s10 : evalLpFunI ([n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 33 33) = some n10
    := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 33 = accP.length + [n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
      get_head_lp n9 _ accP, h_n10]
  have s11 : evalLpFunI ([n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 8 34) = some
    n11 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [get_x2, show 34 = accP.length + [n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp
      [hlenP], get_head_lp n10 _ accP, h_n11]
  have s12 : evalLpFunI ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 6 16) =
    some n12 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x0, get_old _ 16 (by omega), hinvP.hc4, h_n12]
  have s13 : evalLpFunI ([n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 7
    8) = some n13 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x1, get_x2, h_n13]
  have s14 : evalLpFunI ([n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2
    4 36 37) = some n14 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 36 = accP.length + [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by
      simp [hlenP],
        get_in_m_lp [n13] _ accP n12,
        show 37 = accP.length + [n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from
          by simp [hlenP],
        get_head_lp n13 _ accP]; rw [h_n14]
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
    (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7
    (fold_cons_eq s8 (fold_cons_eq s9 (fold_cons_eq s10 (fold_cons_eq s11
    (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14 rfl))))))))))))))

theorem fold_lpPreludeDelta (q0 q1 q2 q3 : OxI.QR) :
    ∃ acc0 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (lpPreludeNodes ++ lpDeltaBlock q0 q1 q2 q3 24) [] = some acc0 ∧
      acc0.length = 51 ∧ LpDeltaInv acc0 := by
  obtain ⟨accP, hfoldP, hlenP, hinvP⟩ := fold_lpPreludeNodes
  have get_x : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      idxGetG (m ++ accP) (6 + j.val) = some (fun x => x j * x j) := fun m j => by
    rw [idxGetG_append m accP (6 + j.val) (by omega)]; exact hinvP.hx j
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 24 →
      idxGetG (m ++ accP) idx = idxGetG accP idx := fun m idx hi =>
    idxGetG_append m accP idx (by omega)
  set X0 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x 2 * x 2
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * x 3
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x 4 * x 4
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x 5 * x 5
  obtain ⟨n0, h_n0⟩ := opaque_fn (fun x => X1 x + X2 x)
  obtain ⟨n1, h_n1⟩ := opaque_fn (fun x => n0 x - X3 x)
  obtain ⟨n2, h_n2⟩ := opaque_fn (fun x => n1 x * n1 x)
  obtain ⟨n3, h_n3⟩ := opaque_fn (fun x => X0 x * n2 x)
  obtain ⟨n4, h_n4⟩ := opaque_fn (fun x => X0 x + X2 x)
  obtain ⟨n5, h_n5⟩ := opaque_fn (fun x => n4 x - X4 x)
  obtain ⟨n6, h_n6⟩ := opaque_fn (fun x => n5 x * n5 x)
  obtain ⟨n7, h_n7⟩ := opaque_fn (fun x => X1 x * n6 x)
  obtain ⟨n8, h_n8⟩ := opaque_fn (fun x => X0 x + X1 x)
  obtain ⟨n9, h_n9⟩ := opaque_fn (fun x => n8 x - X5 x)
  obtain ⟨n10, h_n10⟩ := opaque_fn (fun x => n9 x * n9 x)
  obtain ⟨n11, h_n11⟩ := opaque_fn (fun x => X2 x * n10 x)
  obtain ⟨n12, h_n12⟩ := opaque_fn (fun x => X0 x * 4)
  obtain ⟨n13, h_n13⟩ := opaque_fn (fun x => X1 x * X2 x)
  obtain ⟨n14, h_n14⟩ := opaque_fn (fun x => n12 x * n13 x)
  obtain ⟨n15, h_n15⟩ := opaque_fn (fun x => n14 x - n3 x)
  obtain ⟨n16, h_n16⟩ := opaque_fn (fun x => n15 x - n7 x)
  obtain ⟨n17, h_n17⟩ := opaque_fn (fun x => n16 x - n11 x)
  obtain ⟨n18, h_n18⟩ := opaque_fn (fun x => n1 x * n5 x)
  obtain ⟨n19, h_n19⟩ := opaque_fn (fun x => n18 x * n9 x)
  obtain ⟨n20, h_n20⟩ := opaque_fn (fun x => n17 x + n19 x)
  obtain ⟨n21, h_n21⟩ := opaque_fn (fun x => Real.sqrt (n20 x))
  obtain ⟨n22, h_n22⟩ := opaque_fn (fun x => X3 x + X4 x)
  obtain ⟨n23, h_n23⟩ := opaque_fn (fun x => n22 x + X5 x)
  obtain ⟨n24, h_n24⟩ := opaque_fn (fun x => n8 x + X2 x)
  obtain ⟨n25, h_n25⟩ := opaque_fn (fun x => n24 x + n23 x)
  obtain ⟨n26, h_n26⟩ := opaque_fn (fun x => n21 x * 2)
  have hx0 : idxGetG accP 6 = some X0 := hinvP.hx 0
  have hx1 : idxGetG accP 7 = some X1 := hinvP.hx 1
  have hx2 : idxGetG accP 8 = some X2 := hinvP.hx 2
  have hx3 : idxGetG accP 9 = some X3 := hinvP.hx 3
  have hx4 : idxGetG accP 10 = some X4 := hinvP.hx 4
  have hx5 : idxGetG accP 11 = some X5 := hinvP.hx 5
  have get_x0 : ∀ m, idxGetG (m ++ accP) 6 = some X0 := fun m => by rw [get_old m 6 (by omega), hx0]
  have get_x1 : ∀ m, idxGetG (m ++ accP) 7 = some X1 := fun m => by rw [get_old m 7 (by omega), hx1]
  have get_x2 : ∀ m, idxGetG (m ++ accP) 8 = some X2 := fun m => by rw [get_old m 8 (by omega), hx2]
  have get_x3 : ∀ m, idxGetG (m ++ accP) 9 = some X3 := fun m => by rw [get_old m 9 (by omega), hx3]
  have get_x4 : ∀ m, idxGetG (m ++ accP) 10 = some X4 := fun m => by rw [get_old m 10 (by omega),
    hx4]
  have get_x5 : ∀ m, idxGetG (m ++ accP) 11 = some X5 := fun m => by rw [get_old m 11 (by omega),
    hx5]
  have hInitial := fold_lpDeltaInitial accP hlenP hinvP X0 X1 X2 X3 X4 X5
    n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 hx0 hx1 hx2 hx3 hx4 hx5
    h_n0 h_n1 h_n2 h_n3 h_n4 h_n5 h_n6 h_n7 h_n8 h_n9 h_n10 h_n11 h_n12 h_n13 h_n14
  have s15 : evalLpFunI ([n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP)
    (mk2 3 38 27) = some n15 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 38 = accP.length + [n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length
      from by simp [hlenP],
        get_head_lp n14 _ accP,
        show 27 = accP.length + [n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4] _ accP n3]; rw [h_n15]
  have s16 : evalLpFunI ([n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++
    accP) (mk2 3 39 31) = some n16 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 39 = accP.length + [n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1,
      n0].length from by simp [hlenP],
        get_head_lp n15 _ accP,
        show 31 = accP.length + [n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n15, n14, n13, n12, n11, n10, n9, n8] _ accP n7]; rw [h_n16]
  have s17 : evalLpFunI ([n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
    ++ accP) (mk2 3 40 35) = some n17 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 40 = accP.length + [n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1,
      n0].length from by simp [hlenP],
        get_head_lp n16 _ accP,
        show 35 = accP.length + [n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp
          [hlenP],
        get_in_m_lp [n16, n15, n14, n13, n12] _ accP n11]; rw [h_n17]
  have s18 : evalLpFunI ([n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2,
    n1, n0] ++ accP) (mk2 4 25 29) = some n18 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 25 = accP.length + [n0].length from by simp [hlenP],
        get_in_m_lp [n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2] _ accP
          n1,
        show 29 = accP.length + [n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6] _ accP n5]; rw [h_n18]
  have s19 : evalLpFunI ([n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3,
    n2, n1, n0] ++ accP) (mk2 4 42 33) = some n19 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 42 = accP.length + [n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3,
      n2, n1, n0].length from by simp [hlenP],
        get_head_lp n18 _ accP,
        show 33 = accP.length + [n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n18, n17, n16, n15, n14, n13, n12, n11, n10] _ accP n9]; rw [h_n19]
  have s20 : evalLpFunI ([n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4,
    n3, n2, n1, n0] ++ accP) (mk2 2 41 43) = some n20 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 41 = accP.length + [n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2,
      n1, n0].length from by simp [hlenP],
        get_in_m_lp [n19, n18] _ accP n17,
        show 43 = accP.length + [n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5,
          n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n19 _ accP]; rw [h_n20]
  have s21 : evalLpFunI ([n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5,
    n4, n3, n2, n1, n0] ++ accP) (mks 44 q0 q1 q2 q3) = some n21 := by
    simp only [evalLpFunI, evalLpFun, mks]
    rw [show 44 = accP.length + [n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6,
      n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n20 _ accP]; rw [h_n21]
  have s22 : evalLpFunI ([n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7,
    n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 2 9 10) = some n22 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x3, get_x4, h_n22]
  have s23 : evalLpFunI ([n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8,
    n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 2 46 11) = some n23 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 46 = accP.length + [n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8,
      n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n22 _ accP, get_x5, h_n23]
  have s24 : evalLpFunI ([n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9,
    n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 2 32 8) = some n24 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 32 = accP.length + [n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9] _
          accP n8,
        get_x2, h_n24]
  have s25 : evalLpFunI ([n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10,
    n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 2 48 47) = some n25 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 48 = accP.length + [n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11,
      n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n24 _ accP,
        show 47 = accP.length + [n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10,
          n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n24] _ accP n23]; rw [h_n25]
  have s26 : evalLpFunI ([n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11,
    n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 45 14) = some n26 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show 45 = accP.length + [n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7,
      n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n25, n24, n23, n22] _ accP n21,
        get_old _ 14 (by omega), hinvP.hc2]; rw [h_n26]
  set mD : List ((Fin 6 → ℝ) → ℝ) :=
    [n26, n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8,
      n7, n6, n5, n4, n3, n2, n1, n0]
  have hfoldD : FoldI evalLpFunI (lpDeltaBlock q0 q1 q2 q3 24) accP = some (mD ++ accP) := by
    unfold lpDeltaBlock
    exact fold_append_chain hInitial
      (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18
      (fold_cons_eq s19 (fold_cons_eq s20 (fold_cons_eq s21 (fold_cons_eq s22
      (fold_cons_eq s23 (fold_cons_eq s24 (fold_cons_eq s25 (fold_cons_eq s26 rfl))))))))))))
  have hn20 : n20 = deltaXY := funext fun x => by
    simp only [h_n20, h_n19, h_n18, h_n17, h_n16, h_n15, h_n14, h_n13, h_n12, h_n11, h_n10, h_n9,
      h_n8, h_n7, h_n6, h_n5, h_n4, h_n3, h_n2, h_n1, h_n0, X0, X1, X2, X3, X4, X5]
    exact euler_deltaX_eq (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hn25 : n25 = sumX := funext fun x => by
    unfold sumX
    simp only [h_n25, h_n24, h_n23, h_n22, h_n8, X0, X1, X2, X3, X4, X5]
    ring
  refine ⟨mD ++ accP, fold_append_chain hfoldP hfoldD, by simp [mD, hlenP], ?_⟩
  refine ⟨hinvP.append mD, by simp [mD, hlenP], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 25 = accP.length + [n0].length from by simp [hlenP],
        get_in_m_lp [n26, n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11,
          n10, n9, n8, n7, n6, n5, n4, n3, n2] _ accP n1]
    exact some_eq_some_of_fun_lp fun x => by simp only [h_n1, h_n0, X1, X2, X3]
  · rw [show 29 = accP.length + [n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n26, n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11,
          n10, n9, n8, n7, n6] _ accP n5]
    exact some_eq_some_of_fun_lp fun x => by simp only [h_n5, h_n4, X0, X2, X4]
  · rw [show 33 = accP.length + [n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n26, n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11,
          n10] _ accP n9]
    exact some_eq_some_of_fun_lp fun x => by simp only [h_n9, h_n8, X0, X1, X5]
  · rw [show 45 = accP.length + [n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7,
    n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n26, n25, n24, n23, n22] _ accP n21]
    exact some_eq_some_of_fun_lp fun x => by simp only [h_n21, hn20]
  · rw [show 49 = accP.length + [n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12,
    n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n26] _ accP n25, hn25]
  · rw [show 50 = accP.length + [n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13,
    n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n26 _ accP]
    exact some_eq_some_of_fun_lp fun x => by simp only [h_n26, h_n21, hn20]

/-- `shift_hi` identity: `3*pi/4 + atan((t - 1)/(t + 1)) = pi/2 + atan(t)` for `-1 < t`. -/
theorem arctan_shift_hi {t : ℝ} (ht : -1 < t) :
    (Real.pi / 4) * 3 + Real.arctan ((t - 1) * (t + 1)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := -1) (by linarith)
  rw [Real.arctan_neg, Real.arctan_one] at h
  have harg : (t - 1) * (t + 1)⁻¹ = (t + -1) / (1 - t * -1) := by
    rw [div_eq_mul_inv]; congr 1; ring
  rw [harg, ← h]; ring

/-- Analytic conditions on a root box justifying all 3 Möbius dihedral modes (`plain`, `shift_lo`,
`shift_hi`). -/
structure LpDeltaCond (root : CBox6) : Prop where
  coord_pos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i
  delta_pos : ∀ x, (tBox root).mem x → 0 < deltaXY x
  shift_lo_ok : ∀ x, (tBox root).mem x → ∀ k : Nat, k < 3 →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6))
       *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
  shift_hi_ok : ∀ x, (tBox root).mem x → ∀ k : Nat, k < 3 →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -1 < -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p
       i6)) *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹)

/-- Dihedral angle evaluated after cycling the incident edge coordinates. -/
noncomputable def cycDihY (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
  match k with
  | 0 => dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  | 1 => dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)
  | _ => dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)

private theorem cycPerm_lt (k : Nat) (hk : k < 3) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    i1 < 6 ∧ i2 < 6 ∧ i3 < 6 ∧ i4 < 6 ∧ i5 < 6 ∧ i6 < 6 := by
  match k with | 0 | 1 | 2 => simp [cycPerm] | _ + 3 => omega

private theorem cycPerm_sumX (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    p i1 * p i1 + p i2 * p i2 + p i3 * p i3 + p i4 * p i4 + p i5 * p i5 + p i6 * p i6 = sumX x := by
  match k with
  | 0 => dsimp [cycPerm, sumX]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]
  | 1 | 2 => dsimp [cycPerm, sumX]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; ring
  | _ + 3 => omega

private theorem cycPerm_deltaX (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    deltaX (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6) =
      deltaXY x := by
  match k with
  | 0 => dsimp [cycPerm, deltaXY]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]
  | 1 | 2 =>
    dsimp [cycPerm, deltaXY]
    simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]
    unfold deltaX
    ring
  | _ + 3 => omega

private theorem cycDihY_eq (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    dihY (p i1) (p i2) (p i3) (p i4) (p i5) (p i6) = cycDihY k x := by
  match k with | 0 | 1 | 2 => rfl | _ + 3 => omega

private theorem fold_lpDihShiftLo (acc coreOut : List ((Fin 6 → ℝ) → ℝ))
    (hinv : LpDeltaInv acc) (n12 : (Fin 6 → ℝ) → ℝ) (hcoreLen : coreOut.length = 13)
    (get_n12 : idxGetG (coreOut ++ acc) (acc.length + 12) = some n12) :
    let base := acc.length
    ∃ (result : (Fin 6 → ℝ) → ℝ) (tail : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI
        [mk2 2 (base + 12) 13, mk2 3 13 (base + 12), mk2 5 (base + 14) 0,
          mk2 4 (base + 13) (base + 15), mk2 11 (base + 16) 0, mk2 2 18 (base + 17)]
        (coreOut ++ acc) = some (result :: tail ++ (coreOut ++ acc)) ∧
      tail.length = 5 ∧
      ∀ x, result x = Real.pi / 4 + Real.arctan ((n12 x + 1) * (1 - n12 x)⁻¹) := by
  intro base
  have hbase : 51 ≤ base := hinv.hlen51
  have get_old (m : List ((Fin 6 → ℝ) → ℝ)) (idx : ℕ) (hi : idx < 51) :
      idxGetG (m ++ acc) idx = idxGetG acc idx :=
    idxGetG_append m acc idx (by omega)
  set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
  set n14 : (Fin 6 → ℝ) → ℝ := fun x => 1 - n12 x
  set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
  set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
  set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
  set n18 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 4 + n17 x
  have s13 : evalLpFunI (coreOut ++ acc) (mk2 2 (base + 12) 13) = some n13 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.hc1]
  have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 3 13 (base + 12)) = some n14 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [get_old _ 13 (by omega), hinv.hc1, List.cons_append,
        idxGetG_cons_old _ _ _ (by simp [hcoreLen, base]; omega), get_n12]
  have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 14 = acc.length + (n13 :: coreOut).length from by simp [base, hcoreLen],
        get_head_lp n14 (n13 :: coreOut) acc]
  have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) =
    some n16 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 13 = acc.length + coreOut.length from by simp [base, hcoreLen],
        get_in_m_lp [n15, n14] coreOut acc n13,
        show base + 15 = acc.length + ([n14, n13] ++ coreOut).length from by simp [base, hcoreLen],
        get_head_lp n15 ([n14, n13] ++ coreOut) acc]
  have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base + 16) 0) = some
    n17 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 16 = acc.length + ([n15, n14, n13] ++ coreOut).length from by
          simp [base, hcoreLen],
        get_head_lp n16 ([n15, n14, n13] ++ coreOut) acc]
  have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 18 (base + 17)) =
    some n18 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [get_old _ 18 (by omega), hinv.hPi4,
        show base + 17 = acc.length + ([n16, n15, n14, n13] ++ coreOut).length from by
          simp [base, hcoreLen],
        get_head_lp n17 ([n16, n15, n14, n13] ++ coreOut) acc]
  refine ⟨n18, [n17, n16, n15, n14, n13],
    fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17
      (fold_cons_eq s18 rfl))))),
    rfl, fun _ => rfl⟩

private theorem fold_lpDihShiftHi (acc coreOut : List ((Fin 6 → ℝ) → ℝ))
    (hinv : LpDeltaInv acc) (n12 : (Fin 6 → ℝ) → ℝ) (hcoreLen : coreOut.length = 13)
    (get_n12 : idxGetG (coreOut ++ acc) (acc.length + 12) = some n12) :
    let base := acc.length
    ∃ (result : (Fin 6 → ℝ) → ℝ) (tail : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI
        [mk2 3 (base + 12) 13, mk2 2 (base + 12) 13, mk2 5 (base + 14) 0,
          mk2 4 (base + 13) (base + 15), mk2 11 (base + 16) 0, mk2 4 18 15,
          mk2 2 (base + 18) (base + 17)] (coreOut ++ acc) =
          some (result :: tail ++ (coreOut ++ acc)) ∧
      tail.length = 6 ∧
      ∀ x, result x = (Real.pi / 4) * 3 + Real.arctan ((n12 x - 1) * (n12 x + 1)⁻¹) := by
  intro base
  have hbase : 51 ≤ base := hinv.hlen51
  have get_old (m : List ((Fin 6 → ℝ) → ℝ)) (idx : ℕ) (hi : idx < 51) :
      idxGetG (m ++ acc) idx = idxGetG acc idx :=
    idxGetG_append m acc idx (by omega)
  set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x - 1
  set n14 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
  set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
  set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
  set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
  set n18 : (Fin 6 → ℝ) → ℝ := fun _ => (Real.pi / 4) * 3
  set n19 : (Fin 6 → ℝ) → ℝ := fun x => n18 x + n17 x
  have s13 : evalLpFunI (coreOut ++ acc) (mk2 3 (base + 12) 13) = some n13 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.hc1]
  have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 (base + 12) 13) = some n14 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [List.cons_append, idxGetG_cons_old _ _ _ (by simp [hcoreLen, base]; omega), get_n12,
        ← List.cons_append, get_old _ 13 (by omega), hinv.hc1]
  have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 14 = acc.length + (n13 :: coreOut).length from by simp [base, hcoreLen],
        get_head_lp n14 (n13 :: coreOut) acc]
  have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) =
    some n16 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 13 = acc.length + coreOut.length from by simp [base, hcoreLen],
        get_in_m_lp [n15, n14] coreOut acc n13,
        show base + 15 = acc.length + ([n14, n13] ++ coreOut).length from by simp [base, hcoreLen],
        get_head_lp n15 ([n14, n13] ++ coreOut) acc]
  have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base + 16) 0) = some
    n17 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 16 = acc.length + ([n15, n14, n13] ++ coreOut).length from by
          simp [base, hcoreLen],
        get_head_lp n16 ([n15, n14, n13] ++ coreOut) acc]
  have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 18 15) = some n18
    := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [get_old _ 18 (by omega), hinv.hPi4, get_old _ 15 (by omega), hinv.hc3]
  have s19 : evalLpFunI (([n18, n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 (base + 18)
    (base + 17)) = some n19 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 18 = acc.length + ([n17, n16, n15, n14, n13] ++ coreOut).length from by
          simp [base, hcoreLen],
        get_head_lp n18 ([n17, n16, n15, n14, n13] ++ coreOut) acc,
        show base + 17 = acc.length + ([n16, n15, n14, n13] ++ coreOut).length from by
          simp [base, hcoreLen],
        get_in_m_lp [n18] ([n16, n15, n14, n13] ++ coreOut) acc n17]
  refine ⟨n19, [n18, n17, n16, n15, n14, n13],
    fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17
      (fold_cons_eq s18 (fold_cons_eq s19 rfl)))))),
    rfl, fun _ => rfl⟩

/-- Compositional fold of `lpDihBlock` for ALL 3 cyclic slots and ALL 3 Möbius tags (`0,1,2`). -/
theorem fold_lpDihBlock {root : CBox6} (hcond : LpDeltaCond root)
    (k : Nat) (hk : k < 3) (tag : Nat) (acc : List ((Fin 6 → ℝ) → ℝ))
    (hinv : LpDeltaInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lpDihBlock k tag acc.length).length ∧
      (∀ x, (tBox root).mem x → f_dih x = cycDihY k x) := by
  have hlt := cycPerm_lt k hk
  unfold lpDihBlock
  generalize hperm : cycPerm k = tup at hlt ⊢
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩
  rcases hlt with ⟨h1, h2, h3, h4, h5, h6⟩
  set base := acc.length
  have hbase : 51 ≤ base := hinv.hlen51
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      idxGetG (m ++ acc) j = some (fun x => x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetG_append m acc j (by omega)]; exact hinv.hy ⟨j, hj⟩
  have get_x : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      idxGetG (m ++ acc) (6 + j) = some (fun x => x ⟨j, hj⟩ * x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetG_append m acc (6 + j) (by omega)]; exact hinv.hx ⟨j, hj⟩
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 51 →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx (by
        omega)
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * x ⟨i1, h1⟩
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i2, h2⟩ * x ⟨i2, h2⟩
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i3, h3⟩ * x ⟨i3, h3⟩
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i4, h4⟩ * x ⟨i4, h4⟩
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i5, h5⟩ * x ⟨i5, h5⟩
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i6, h6⟩ * x ⟨i6, h6⟩
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => X5 x - X3 x
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => X2 x - X6 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => X4 x * 3
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * 2
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => sumX x - n4 x
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n5 x - n3 x
  set n7 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * n6 x
  set n8 : (Fin 6 → ℝ) → ℝ := fun x => n2 x + n7 x
  set n9 : (Fin 6 → ℝ) → ℝ := fun x => 0 - n8 x
  set n10 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2)
  set n11 : (Fin 6 → ℝ) → ℝ := fun x => (n10 x)⁻¹
  set n12 : (Fin 6 → ℝ) → ℝ := fun x => n9 x * n11 x
  set coreOut : List ((Fin 6 → ℝ) → ℝ) := [n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
  have hcore : FoldI evalLpFunI
      [mk2 3 (6 + i5) (6 + i3), mk2 3 (6 + i2) (6 + i6), mk2 4 base (base + 1),
       mk2 4 (6 + i4) 15, mk2 4 (6 + i1) 14, mk2 3 49 (base + 4), mk2 3 (base + 5) (base + 3),
       mk2 4 (6 + i1) (base + 6), mk2 2 (base + 2) (base + 7), mk2 3 12 (base + 8),
       mk2 4 i1 50, mk2 5 (base + 10) 0, mk2 4 (base + 9) (base + 11)] acc
      = some (coreOut ++ acc) := by
    have s0 : evalLpFunI acc (mk2 3 (6 + i5) (6 + i3)) = some n0 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hx ⟨i5, h5⟩, hinv.hx ⟨i3, h3⟩]
    have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 (6 + i2) (6 + i6)) = some n1 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x [n0] i2 h2, get_x [n0] i6 h6]
    have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc,
          show base = acc.length + [].length from by simp [base], get_in_m_lp [n1] [] acc n0]
    have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (6 + i4) 15) = some n3 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x _ i4 h4, get_old _ 15 (by omega), hinv.hc3]
    have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) 14) = some n4 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x _ i1 h1, get_old _ 14 (by omega), hinv.hc2]
    have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 49 (base + 4)) = some n5 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 49 (by omega), hinv.hS, show base + 4 = acc.length + [n3, n2, n1, n0].length
        from by simp [base],
          get_head_lp n4 [n3, n2, n1, n0] acc]
    have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 5) (base + 3)) = some n6
      := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base], get_head_lp
        n5 _ acc,
          show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_lp [n5, n4]
            [n2, n1, n0] acc n3]
    have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) (base + 6)) = some n7
      := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_x _ i1 h1, show base + 6 = acc.length + [n5, n4, n3, n2, n1, n0].length from by simp
        [base], get_head_lp n6 _ acc]
    have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 2) (base + 7)) =
      some n8 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_in_m_lp [n7, n6, n5,
        n4, n3] [n1, n0] acc n2,
          show base + 7 = acc.length + [n6, n5, n4, n3, n2, n1, n0].length from by simp [base],
            get_head_lp n7 _ acc]
    have s9 : evalLpFunI ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 12 (base + 8)) = some
      n9 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 12 (by omega), hinv.hc0,
          show base + 8 = acc.length + [n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base],
            get_head_lp n8 _ acc]
    have s10 : evalLpFunI ([n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 i1 50) = some n10
      := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_y _ i1 h1, get_old _ 50 (by omega), hinv.h2SqrtD]
    have s11 : evalLpFunI ([n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 5 (base + 10)
      0) = some n11 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 10 = acc.length + [n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp
        [base], get_head_lp n10 _ acc]
    have s12 : evalLpFunI ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (base +
      9) (base + 11)) = some n12 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 9 = acc.length + [n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp
        [base],
          get_in_m_lp [n11, n10] [n8, n7, n6, n5, n4, n3, n2, n1, n0] acc n9,
          show base + 11 = acc.length + [n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by
            simp [base],
          get_head_lp n11 _ acc]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
      (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7
      (fold_cons_eq s8 (fold_cons_eq s9 (fold_cons_eq s10 (fold_cons_eq s11
      (fold_cons_eq s12 rfl))))))))))))
  have hn8_eq : ∀ x, n8 x = deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x) := by
    intro x
    have hS := cycPerm_sumX k hk x; rw [hperm] at hS; dsimp only at hS
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hS
    simp only [n8, n2, n0, n1, n7, n6, n5, n4, n3]; rw [← hS]; exact dX4_S_eq _ _ _ _ _ _
  have hplain_eq : ∀ x, (tBox root).mem x → Real.pi / 2 + Real.arctan (n12 x) = cycDihY k x := by
    intro x hx
    have hDpos := hcond.delta_pos x hx
    have hypos := hcond.coord_pos x hx ⟨i1, h1⟩
    have hsym := cycPerm_deltaX k hk x; rw [hperm] at hsym; dsimp only at hsym
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hsym
    have hdy := cycDihY_eq k hk x; rw [hperm] at hdy; dsimp only at hdy
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hdy
    rw [← hdy, Kepler.Nli.Engines.OxCompact.dihY_eq_atn hypos (by rw [hsym]; exact hDpos), hsym]
    have hsq : x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) *
      deltaXY x) := by
      rw [sqrt_4_mul_sq_mul hypos]; ring
    simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; rw [hsq]
  have get_n12 : idxGetG (coreOut ++ acc) (base + 12) = some n12 := by
    rw [show base + 12 = acc.length + [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from
      by simp [base]]
    exact get_head_lp n12 _ acc
  by_cases ht0 : (tag == 0) = true
  · simp only [ht0, ↓reduceIte, fold_append, hcore, Option.bind_some]
    set n13 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n12 x)
    set n14 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 2 + n13 x
    have s13 : evalLpFunI (coreOut ++ acc) (mk2 11 (base + 12) 0) = some n13 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_n12]
    have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 17 (base + 13)) = some n14 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 17 (by omega), hinv.hPi2,
          show base + 13 = acc.length + coreOut.length from by simp [base, coreOut], get_head_lp n13
            coreOut acc]
    exact ⟨n14, n13 :: coreOut, fold_cons_eq s13 (fold_cons_eq s14 rfl), rfl, hplain_eq⟩
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
    by_cases ht1 : (tag == 1) = true
    · simp only [ht1, ↓reduceIte, fold_append, hcore, Option.bind_some]
      obtain ⟨result, tail, hfold, htail, hvalue⟩ :=
        fold_lpDihShiftLo acc coreOut hinv n12 rfl get_n12
      refine ⟨result, tail ++ coreOut, ?_, ?_, fun x hx => ?_⟩
      · simpa only [List.cons_append, List.append_assoc] using hfold
      · change (result :: tail ++ coreOut).length = 19
        simp [htail, coreOut]
      · have hsh := hcond.shift_lo_ok x hx k hk; rw [hperm] at hsh; dsimp only at hsh
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hsh
        have htlt : n12 x < 1 := by
          simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]
          exact hsh
        rw [hvalue x, ← hplain_eq x hx]
        exact arctan_shift_lo htlt
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte, fold_append, hcore, Option.bind_some]
      obtain ⟨result, tail, hfold, htail, hvalue⟩ :=
        fold_lpDihShiftHi acc coreOut hinv n12 rfl get_n12
      refine ⟨result, tail ++ coreOut, ?_, ?_, fun x hx => ?_⟩
      · simpa only [List.cons_append, List.append_assoc] using hfold
      · change (result :: tail ++ coreOut).length = 20
        simp [htail, coreOut]
      · have hsh := hcond.shift_hi_ok x hx k hk; rw [hperm] at hsh; dsimp only at hsh
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hsh
        have htgt : -1 < n12 x := by
          simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]
          exact hsh
        rw [hvalue x, ← hplain_eq x hx]
        exact arctan_shift_hi htgt

/-- Helper: fold of `appendAffineTerms`. -/
theorem fold_appendAffineTerms (cy : Fin 6 → OxI.QR) :
    ∀ (k : Nat) (acc : List ((Fin 6 → ℝ) → ℝ)) (fAcc : (Fin 6 → ℝ) → ℝ),
      LpPreludeInv acc →
      idxGetG acc (acc.length - 1) = some fAcc →
      ∃ (fOut : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
        FoldI evalLpFunI (appendAffineTerms cy k (acc.length - 1) acc.length) acc = some (fOut ::
          more) ∧
        (fOut :: more).length = acc.length + (appendAffineTerms cy k (acc.length - 1)
          acc.length).length ∧
        (∀ x, fOut x = fAcc x + ∑ i : Fin 6, if k ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) :=
          by
  intro k
  have hrec : ∀ (m : Nat) (k : Nat), 6 - k = m →
      ∀ (acc : List ((Fin 6 → ℝ) → ℝ)) (fAcc : (Fin 6 → ℝ) → ℝ),
        LpPreludeInv acc →
        idxGetG acc (acc.length - 1) = some fAcc →
        ∃ (fOut : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
          FoldI evalLpFunI (appendAffineTerms cy k (acc.length - 1) acc.length) acc = some (fOut ::
            more) ∧
          (fOut :: more).length = acc.length + (appendAffineTerms cy k (acc.length - 1)
            acc.length).length ∧
          (∀ x, fOut x = fAcc x + ∑ i : Fin 6, if k ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) :=
            by
    intro m
    induction m with
    | zero =>
      intro k hk acc fAcc hinv htop
      have hk0 : 6 - k = 0 := hk
      unfold appendAffineTerms; rw [hk0]; dsimp only [appendAffineAux]
      cases acc with
      | nil => have := hinv.hlen; simp at this
      | cons hd tl =>
        have hhd : hd = fAcc := by
          have : idxGetG (hd :: tl) ((hd :: tl).length - 1) = some hd := by
            simp only [List.length_cons, Nat.add_sub_cancel]; exact idxGetG_cons_top hd tl
          rw [this] at htop; exact Option.some.inj htop
        subst hhd
        refine ⟨hd, tl, rfl, by simp, fun x => ?_⟩
        have hsum0 : (∑ i : Fin 6, if k ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [ite_eq_right]; intro h; omega
        rw [hsum0, add_zero]
    | succ m ih =>
      intro k hk acc fAcc hinv htop
      have hlt : k < 6 := by omega
      have hhl : 24 ≤ acc.length := hinv.hlen
      have hk1 : 6 - (k + 1) = m := by omega
      have hdef : ∀ k' a' b', appendAffineAux cy (6 - k') k' a' b' = appendAffineTerms cy k' a' b'
        := fun _ _ _ => rfl
      unfold appendAffineTerms; rw [hk]; dsimp only [appendAffineAux]; simp only [hlt, ↓reduceDIte]
      simp only [← hk1, hdef]
      by_cases hcz : ((cy ⟨k, hlt⟩).n == 0) = true
      · simp only [hcz, ↓reduceIte]
        have hcq0 : (qrToQ (cy ⟨k, hlt⟩) : ℝ) = 0 := by
          have hn0 : (cy ⟨k, hlt⟩).n = 0 := beq_iff_eq.mp hcz
          simp [qrToQ_def, hn0]
        obtain ⟨fOut, more, hfold, hlen, heq⟩ := ih (k + 1) (by omega) acc fAcc hinv htop
        refine ⟨fOut, more, hfold, hlen, fun x => ?_⟩
        rw [heq x]; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hik : i.val = k
        · have hi_eq : i = ⟨k, hlt⟩ := Fin.ext hik
          subst hi_eq; simp [hcq0]
        · have hiff : (k + 1 ≤ i.val) ↔ (k ≤ i.val) := by omega
          simp [hiff]
      · simp only [hcz, Bool.false_eq_true, ↓reduceIte]
        set c := cy ⟨k, hlt⟩
        set base := acc.length
        set n0 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ c : ℝ)
        set n1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨k, hlt⟩ * n0 x
        set n2 : (Fin 6 → ℝ) → ℝ := fun x => fAcc x + n1 x
        have s0 : evalLpFunI acc (mkc c) = some n0 := rfl
        have s1 : evalLpFunI (n0 :: acc) (mk2 4 k base) = some n1 := by
          simp only [evalLpFunI, evalLpFun, mk2]
          rw [idxGetG_cons_old n0 acc k (by omega), hinv.hy ⟨k, hlt⟩, idxGetG_cons_top n0 acc]
        have s2 : evalLpFunI (n1 :: n0 :: acc) (mk2 2 (base - 1) (base + 1)) = some n2 := by
          simp only [evalLpFunI, evalLpFun, mk2]
          rw [show n1 :: n0 :: acc = [n1, n0] ++ acc from rfl,
              idxGetG_append [n1, n0] acc (base - 1) (by omega), htop,
              show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc]
        have hblk : FoldI evalLpFunI [mkc c, mk2 4 k base, mk2 2 (base - 1) (base + 1)] acc =
            some (n2 :: n1 :: n0 :: acc) := fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl))
        have hacc' : (n2 :: n1 :: n0 :: acc).length = base + 3 := by simp [base]
        have htop' : idxGetG (n2 :: n1 :: n0 :: acc) ((n2 :: n1 :: n0 :: acc).length - 1) = some n2
          := by
          simp only [List.length_cons, Nat.add_sub_cancel]; exact idxGetG_cons_top n2 _
        have hinv' : LpPreludeInv (n2 :: n1 :: n0 :: acc) := hinv.append [n2, n1, n0]
        obtain ⟨fOut, more, hfold2, hlen2, heq2⟩ := ih (k + 1) (by omega) (n2 :: n1 :: n0 :: acc) n2
          hinv' htop'
        rw [hacc', show base + 3 - 1 = base + 2 from by omega] at hfold2 hlen2
        refine ⟨fOut, more, fold_append_chain hblk hfold2, ?_, fun x => ?_⟩
        · rw [hlen2]; simp [base]; omega
        · rw [heq2 x]
          have hsum_split : (∑ i : Fin 6, if k ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) =
              x ⟨k, hlt⟩ * (qrToQ c : ℝ) +
              (∑ i : Fin 6, if k + 1 ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hlt⟩ : Fin 6))]
            simp only [le_refl, ↓reduceIte, c]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hlt⟩ : Fin 6))]
            simp only [show ¬ k + 1 ≤ k from by omega, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i.val ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hiff : (k ≤ i.val) ↔ (k + 1 ≤ i.val) := by omega
            simp [hiff]
          rw [hsum_split]; simp only [n2, n1, n0]; ring
  exact fun acc fAcc hinv htop => hrec (6 - k) k rfl acc fAcc hinv htop

end Kepler.Nli.Engines.LpCompact
