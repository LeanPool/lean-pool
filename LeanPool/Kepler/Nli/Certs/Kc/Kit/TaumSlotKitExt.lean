/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Kc.Kit.TaumSlotKit
public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4SharpRoute

/-!
# Taum Slot Kit Ext

Kepler.Nli.Certs.Kc.Kit.TaumSlotKitExt — lane `taum-kit-a-slots-w1` (2026-12-09).

DIRTY-slot (`y1`/`y3`) a-parameterized derivative lemmas for the
`taum + a·dihY` combo.  Unlike the clean slots `y4`/`y5`/`y6` (single `xrr`
chain into the `TaumMonoBridge` machine), a dirty slot moves the rho
coefficient AND two `xrr` chains simultaneously, so the derivative is a
7-term expression.  Math red line honored: NO monotonicity is claimed; the
kit exposes the EXACT derivative (`slotDerivY1`/`slotDerivY3`), its exact
equality lemma, a parametric magnitude bound, and interval
MonotoneOn/AntitoneOn wrappers conditioned on per-point sign hypotheses —
the shape a branch-and-bound tree consumes per split.

Mechanism: in the `taumCombo_eq_xrr` frame the combo is
`(rho y1 + a)·X(u,v,w) + rho y2·X(v,w,u) + rho y3·X(w,u,v) − (1+const1)π`
with `X = dihXf 4 4 4`, `u = xrr y2 y3 y4`, `v = xrr y1 y3 y5`,
`w = xrr y1 y2 y6`.  Each X-term varies in TWO of the slots `(x4,x5,x6)`;
both `deltaX 4 4 4` and `deltaX4 4 4 4` restricted to any such pair admit
closed quadratic/affine forms (`dP2`/`dQ2_*`, numerically verified), so the
two-chain derivative reduces to single chains via the landed
`g4d_hasDerivAt_dihXf_aux` (which takes arbitrary differentiable `f`,`g`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Kc

open Kepler.Text
open Filter
open scoped Topology


/-! ## 0. `const1 > 0` and the rho derivative -/

/-- `const1 = solY 2 2 2 2 2 2 / π > 0` (via the landed `pi_mul_const1`:
`π·const1 = sol0 = 3·arccos(1/3) − π` definitionally, and `arccos(1/3) > π/3`). -/
theorem const1_pos : 0 < const1 := by
  have hpc := pi_mul_const1
  have h1 : const1 = sol0 * (1 / Real.pi) := by
    rw [← hpc]
    field_simp
  rw [h1]
  exact mul_pos sol0Pos_p19 (by positivity)

/-- `rho` is affine with slope `25/13 · const1` (from the landed `rho_eq`). -/
theorem rho_hasDerivAt (y : ℝ) : HasDerivAt rho ((25 / 13) * const1) y := by
  have hfun : rho = fun y => 1 + (25 / 13) * const1 * (y - 2) := funext rho_eq
  rw [hfun]
  exact (((hasDerivAt_const (x := y) (1)).add
    (((hasDerivAt_id y).sub (hasDerivAt_const (x := y) 2)).const_mul
      ((25 / 13) * const1)))).congr_deriv (by ring)

theorem rho_slope_pos : 0 < (25 / 13) * const1 := by
  have h13 : (0:ℝ) < 25 / 13 := by norm_num
  exact mul_pos h13 const1_pos

/-! ## 1. The `xrr` first-argument chain -/

/-- rate of change of `xrr` in its FIRST argument. -/
noncomputable def dxrrFst (y1 y2 y6 : ℝ) : ℝ :=
  4 * (y2 * y2 - y1 * y1 - y6 * y6) / (y1 * y1 * y2)

theorem dxrrFst_def' (y1 y2 y6 : ℝ) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) :
    dxrrFst y1 y2 y6
      = -4 / y2 + 4 * y2 / (y1 * y1) - 4 * y6 * y6 / (y1 * y1 * y2) := by
  simp only [dxrrFst]
  field_simp
  ring

/-- `xrr` is differentiable in its first argument (rational, nonzero args). -/
theorem xrr_hasDerivAt_fst (y1 y2 y6 : ℝ) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) :
    HasDerivAt (fun q => xrr q y2 y6) (dxrrFst y1 y2 y6) y1 := by
  have hid : HasDerivAt (fun q => q) 1 y1 := hasDerivAt_id y1
  have hinv : HasDerivAt (fun q => q⁻¹) (-(y1⁻¹) ^ 2) y1 :=
    (HasDerivAt.inv (hasDerivAt_id y1) hy1).congr_deriv (by
      simp only [id_eq]
      field_simp)
  have hb : HasDerivAt (fun q => 8 - 4 * q / y2 - 4 * y2 / q
      + 4 * y6 * y6 / (y2 * q)) (dxrrFst y1 y2 y6) y1 := by
    have hcore := ((((hasDerivAt_const (x := y1) (8)).sub
      (hid.const_mul (4 / y2))).sub
      ((hinv.const_mul (4 * y2)))).add
      (hinv.const_mul (4 * y6 * y6 / y2)))
    have hPiEq : ((((fun x => 8) - (fun z => (4 / y2) * z)) - (fun z => (4 * y2) * (z⁻¹)))
        + (fun z => (4 * y6 * y6 / y2) * (z⁻¹)))
        = fun q => 8 - 4 * q / y2 - 4 * y2 / q + 4 * y6 * y6 / (y2 * q) := by
      funext y
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [← hPiEq]
    have h1 : (0 - (4 / y2) * 1 - (4 * y2) * (-(y1⁻¹) ^ 2))
        + (4 * y6 * y6 / y2) * (-(y1⁻¹) ^ 2) = dxrrFst y1 y2 y6 := by
      simp only [dxrrFst_def' y1 y2 y6 hy1 hy2]
      field_simp
      ring
    exact hcore.congr_deriv h1
  refine hb.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q in 𝓝 y1, q ≠ 0 := ContinuousAt.eventually_ne continuousAt_id hy1
  filter_upwards [hev] with q hq
  unfold xrr
  field_simp
  ring

/-- `xrr` derivative in the THIRD argument (from the landed derived form). -/
theorem xrr_hasDerivAt_thd (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    HasDerivAt (fun q => xrr y1 y2 q) (8 * y6 / (y1 * y2)) y6 :=
  ((derived_form_xrr_p22 y1 y2 y6) ⟨hy1, hy2⟩).hasDerivAt (by simp)

/-! ## 2. The two-slot reduced forms of `deltaX` / `deltaX4` at base `(4,4,4)` -/

/-- `deltaX 4 4 4` restricted to any two of the last three slots (the other
held at `u`) is this bivariate quadratic (identical for all three pairs). -/
noncomputable def dP2 (u A B : ℝ) : ℝ :=
  (-4 * u * u) + ((8 * u) * (A + B) - ((4 * (A * A)) + (4 * (B * B)))
    + ((8 - u) * (A * B)))

/-- chain rate of `dP2 u (v t) (w t)` (shape-matched to the HasDerivAt
assembly `(hv.add hw).const_mul (8*u) − (hv.mul hv / hw.mul hw scaled)
+ hZ.const_mul (8−u)` so the kit lemmas close by defeq + pointwise ring). -/
noncomputable def dP2' (u v w v' w' : ℝ) : ℝ :=
  (0 + ((8 * u) * (v' + w') - ((4 * (v' * v + v * v')) + (4 * (w' * w + w * w')))))
    + ((8 - u) * (v' * w + v * w'))

/-- `deltaX4 4 4 4 u A B` (slots `x5,x6` varying; `x4 = u`). -/
noncomputable def dQ56 (u A B : ℝ) : ℝ := -8 * u + 8 * A + 8 * B - A * B
/-- chain rate of `dQ56 u (v t) (w t)`. -/
noncomputable def dQ56' (u v w v' w' : ℝ) : ℝ :=
  let _ := u
  (((0 + 8 * v') + 8 * w')) - (v' * w + v * w')

/-- `deltaX4 4 4 4 A B u` (slots `x4,x5` varying; `x6 = u`). -/
noncomputable def dQ45 (u A B : ℝ) : ℝ := -8 * A + 8 * B + 8 * u - u * B
/-- chain rate of `dQ45 u (v t) (w t)`. -/
noncomputable def dQ45' (u v w v' w' : ℝ) : ℝ :=
  let _ := (v, w)
  (((0 + (-8 * v')) + 8 * w')) - (u * w')

/-- `deltaX4 4 4 4 A u B` (slots `x4,x6` varying; `x5 = u`). -/
noncomputable def dQ46 (u A B : ℝ) : ℝ := -8 * A + 8 * u + 8 * B - u * B
/-- chain rate of `dQ46 u (v t) (w t)`. -/
noncomputable def dQ46' (u v w v' w' : ℝ) : ℝ :=
  let _ := (v, w)
  (((0 + (-8 * v')) + 8 * w')) - (u * w')

/-- the aux-form derivative value for a two-chain `dihXf 4 4 4` term. -/
noncomputable def dxG (Δ Δ4 f' g' : ℝ) : ℝ :=
  (2 * 4 * Δ4 * f' - 4 * 4 * Δ * g')
    / (Real.sqrt (4 * 4 * Δ) * (4 * 4 * Δ + Δ4 ^ 2))

theorem deltaX_eq_dP2_56 (u A B : ℝ) : deltaX 4 4 4 u A B = dP2 u A B := by
  unfold deltaX dP2
  ring

theorem deltaX_eq_dP2_45 (u A B : ℝ) : deltaX 4 4 4 A B u = dP2 u A B := by
  unfold deltaX dP2
  ring

theorem deltaX_eq_dP2_46 (u A B : ℝ) : deltaX 4 4 4 A u B = dP2 u A B := by
  unfold deltaX dP2
  ring

theorem deltaX4_eq_dQ56 (u A B : ℝ) : deltaX4 4 4 4 u A B = dQ56 u A B := by
  unfold deltaX4 dQ56
  ring

theorem deltaX4_eq_dQ45 (u A B : ℝ) : deltaX4 4 4 4 A B u = dQ45 u A B := by
  unfold deltaX4 dQ45
  ring

theorem deltaX4_eq_dQ46 (u A B : ℝ) : deltaX4 4 4 4 A u B = dQ46 u A B := by
  unfold deltaX4 dQ46
  ring

/-! ## 3. Two-chain `dihXf 4 4 4` derivatives (via `g4d_hasDerivAt_dihXf_aux`) -/

/-- `dihXf 4 4 4 u (v t) (w t)` with BOTH slots `x5,x6` varying. -/
theorem dihXf_twoChain_56 (u : ℝ) (v w : ℝ → ℝ) (v' w' t : ℝ)
    (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t)
    (hΔ : 0 < deltaX 4 4 4 u (v t) (w t)) :
    HasDerivAt (fun q => dihXf 4 4 4 u (v q) (w q))
      (dxG (deltaX 4 4 4 u (v t) (w t)) (deltaX4 4 4 4 u (v t) (w t))
        (dP2' u (v t) (w t) v' w') (dQ56' u (v t) (w t) v' w')) t := by
  have hZ : HasDerivAt (fun q => v q * w q) (v' * w t + v t * w') t := hv.mul hw
  have hf : HasDerivAt (fun q => deltaX 4 4 4 u (v q) (w q))
      (dP2' u (v t) (w t) v' w') t := by
    have hPiEq : ((fun x => -4 * u * u) + ((fun y => 8 * u * (v + w) y)
        - ((fun y => 4 * (v * v) y) + fun y => 4 * (w * w) y)))
        + (fun y => (8 - u) * (v y * w y)) = fun q => dP2 u (v q) (w q) := by
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, dP2]
      ring
    rw [show (fun q => deltaX 4 4 4 u (v q) (w q)) = fun q =>
        dP2 u (v q) (w q) from funext (fun q => deltaX_eq_dP2_56 u (v q) (w q)),
      ← hPiEq]
    exact ((((hasDerivAt_const (x := t) (-4 * u * u))).add
        (((hv.add hw).const_mul (8 * u)).sub
          (((hv.mul hv).const_mul 4).add ((hw.mul hw).const_mul 4)))).add
      (hZ.const_mul (8 - u))).congr_deriv rfl
  have hg : HasDerivAt (fun q => deltaX4 4 4 4 u (v q) (w q))
      (dQ56' u (v t) (w t) v' w') t := by
    have hcore := ((((hasDerivAt_const (x := t) (-8 * u))).add (hv.const_mul 8)).add
      (hw.const_mul 8)).sub hZ
    have hPiEq : ((((fun _x => -8 * u) + (fun z => 8 * v z)) + (fun z => 8 * w z))
        - (fun z => v z * w z)) = fun q => dQ56 u (v q) (w q) := by
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, dQ56]
    rw [show (fun q => deltaX4 4 4 4 u (v q) (w q)) = fun q =>
        dQ56 u (v q) (w q) from funext (fun q => deltaX4_eq_dQ56 u (v q) (w q)),
      ← hPiEq]
    exact hcore.congr_deriv rfl
  exact g4d_hasDerivAt_dihXf_aux (x1 := 4) (by norm_num) hf hg hΔ

/-- `dihXf 4 4 4 (v t) (w t) u` with BOTH slots `x4,x5` varying (`x6 = u`). -/
theorem dihXf_twoChain_45 (u : ℝ) (v w : ℝ → ℝ) (v' w' t : ℝ)
    (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t)
    (hΔ : 0 < deltaX 4 4 4 (v t) (w t) u) :
    HasDerivAt (fun q => dihXf 4 4 4 (v q) (w q) u)
      (dxG (deltaX 4 4 4 (v t) (w t) u) (deltaX4 4 4 4 (v t) (w t) u)
        (dP2' u (v t) (w t) v' w') (dQ45' u (v t) (w t) v' w')) t := by
  have hZ : HasDerivAt (fun q => v q * w q) (v' * w t + v t * w') t := hv.mul hw
  have hf : HasDerivAt (fun q => deltaX 4 4 4 (v q) (w q) u)
      (dP2' u (v t) (w t) v' w') t := by
    have hPiEq : ((fun x => -4 * u * u) + ((fun y => 8 * u * (v + w) y)
        - ((fun y => 4 * (v * v) y) + fun y => 4 * (w * w) y)))
        + (fun y => (8 - u) * (v y * w y)) = fun q => dP2 u (v q) (w q) := by
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, dP2]
      ring
    rw [show (fun q => deltaX 4 4 4 (v q) (w q) u) = fun q =>
        dP2 u (v q) (w q) from funext (fun q => deltaX_eq_dP2_45 u (v q) (w q)),
      ← hPiEq]
    exact ((((hasDerivAt_const (x := t) (-4 * u * u))).add
        (((hv.add hw).const_mul (8 * u)).sub
          (((hv.mul hv).const_mul 4).add ((hw.mul hw).const_mul 4)))).add
      (hZ.const_mul (8 - u))).congr_deriv rfl
  have hg : HasDerivAt (fun q => deltaX4 4 4 4 (v q) (w q) u)
      (dQ45' u (v t) (w t) v' w') t := by
    have hcore := ((((hasDerivAt_const (x := t) (8 * u))).add
      ((hv.const_mul (-8)))).add (hw.const_mul 8)).sub (hw.const_mul u)
    have hPiEq : ((((fun _x => 8 * u) + (fun z => (-8) * v z)) + (fun z => 8 * w z))
        - (fun z => u * w z)) = fun q => dQ45 u (v q) (w q) := by
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, dQ45]
      ring
    rw [show (fun q => deltaX4 4 4 4 (v q) (w q) u) = fun q =>
        dQ45 u (v q) (w q) from funext (fun q => deltaX4_eq_dQ45 u (v q) (w q)),
      ← hPiEq]
    exact hcore.congr_deriv rfl
  exact g4d_hasDerivAt_dihXf_aux (x1 := 4) (by norm_num) hf hg hΔ

/-- `dihXf 4 4 4 (v t) u (w t)` with BOTH slots `x4,x6` varying (`x5 = u`). -/
theorem dihXf_twoChain_46 (u : ℝ) (v w : ℝ → ℝ) (v' w' t : ℝ)
    (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t)
    (hΔ : 0 < deltaX 4 4 4 (v t) u (w t)) :
    HasDerivAt (fun q => dihXf 4 4 4 (v q) u (w q))
      (dxG (deltaX 4 4 4 (v t) u (w t)) (deltaX4 4 4 4 (v t) u (w t))
        (dP2' u (v t) (w t) v' w') (dQ46' u (v t) (w t) v' w')) t := by
  have hZ : HasDerivAt (fun q => v q * w q) (v' * w t + v t * w') t := hv.mul hw
  have hf : HasDerivAt (fun q => deltaX 4 4 4 (v q) u (w q))
      (dP2' u (v t) (w t) v' w') t := by
    have hPiEq : ((fun x => -4 * u * u) + ((fun y => 8 * u * (v + w) y)
        - ((fun y => 4 * (v * v) y) + fun y => 4 * (w * w) y)))
        + (fun y => (8 - u) * (v y * w y)) = fun q => dP2 u (v q) (w q) := by
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, dP2]
      ring
    rw [show (fun q => deltaX 4 4 4 (v q) u (w q)) = fun q =>
        dP2 u (v q) (w q) from funext (fun q => deltaX_eq_dP2_46 u (v q) (w q)),
      ← hPiEq]
    exact ((((hasDerivAt_const (x := t) (-4 * u * u))).add
        (((hv.add hw).const_mul (8 * u)).sub
          (((hv.mul hv).const_mul 4).add ((hw.mul hw).const_mul 4)))).add
      (hZ.const_mul (8 - u))).congr_deriv rfl
  have hg : HasDerivAt (fun q => deltaX4 4 4 4 (v q) u (w q))
      (dQ46' u (v t) (w t) v' w') t := by
    have hcore := ((((hasDerivAt_const (x := t) (8 * u))).add
      ((hv.const_mul (-8)))).add (hw.const_mul 8)).sub (hw.const_mul u)
    have hPiEq : ((((fun _x => 8 * u) + (fun z => (-8) * v z)) + (fun z => 8 * w z))
        - (fun z => u * w z)) = fun q => dQ46 u (v q) (w q) := by
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, dQ46]
      ring
    rw [show (fun q => deltaX4 4 4 4 (v q) u (w q)) = fun q =>
        dQ46 u (v q) (w q) from funext (fun q => deltaX4_eq_dQ46 u (v q) (w q)),
      ← hPiEq]
    exact hcore.congr_deriv rfl
  exact g4d_hasDerivAt_dihXf_aux (x1 := 4) (by norm_num) hf hg hΔ

/-! ## 4. The dirty-slot derivative values and main theorems -/

private theorem pi_add_sol0'' : Real.pi + sol0 = (1 + const1) * Real.pi := by
  rw [← pi_mul_const1]
  field_simp

private theorem deltaY_cont_slot1 (y2 y3 y4 y5 y6 : ℝ) :
    Continuous (fun q => deltaY q y2 y3 y4 y5 y6) := by
  unfold deltaY deltaX
  continuity

private theorem deltaY_cont_slot3 (y1 y2 y4 y5 y6 : ℝ) :
    Continuous (fun q => deltaY y1 y2 q y4 y5 y6) := by
  unfold deltaY deltaX
  continuity

/-- the `y1`-slot derivative value of the combo (exact, 4-term). -/
noncomputable def slotDerivY1 (a y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (25 / 13) * const1 * dihXf 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)
    + (rho y1 + a) * dxG (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6))
        (deltaX4 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6))
        (dP2' (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)
          (dxrrFst y1 y3 y5) (dxrrFst y1 y2 y6))
        (dQ56' (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)
          (dxrrFst y1 y3 y5) (dxrrFst y1 y2 y6))
    + rho y2 * dxG (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4))
        (deltaX4 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4))
        (dP2' (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)
          (dxrrFst y1 y3 y5) (dxrrFst y1 y2 y6))
        (dQ45' (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)
          (dxrrFst y1 y3 y5) (dxrrFst y1 y2 y6))
    + rho y3 * dxG (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5))
        (deltaX4 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5))
        (dP2' (xrr y2 y3 y4) (xrr y1 y2 y6) (xrr y1 y3 y5)
          (dxrrFst y1 y2 y6) (dxrrFst y1 y3 y5))
        (dQ46' (xrr y2 y3 y4) (xrr y1 y2 y6) (xrr y1 y3 y5)
          (dxrrFst y1 y2 y6) (dxrrFst y1 y3 y5))

/-- the `y3`-slot derivative value of the combo (exact, 4-term). -/
noncomputable def slotDerivY3 (a y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (25 / 13) * const1 * dihXf 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
    + (rho y1 + a) * dxG (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6))
        (deltaX4 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6))
        (dP2' (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
          (dxrrFst y3 y2 y4) (dxrrFst y3 y1 y5))
        (dQ45' (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
          (dxrrFst y3 y2 y4) (dxrrFst y3 y1 y5))
    + rho y2 * dxG (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4))
        (deltaX4 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4))
        (dP2' (xrr y1 y2 y6) (xrr y1 y3 y5) (xrr y2 y3 y4)
          (dxrrFst y3 y1 y5) (dxrrFst y3 y2 y4))
        (dQ46' (xrr y1 y2 y6) (xrr y1 y3 y5) (xrr y2 y3 y4)
          (dxrrFst y3 y1 y5) (dxrrFst y3 y2 y4))
    + rho y3 * dxG (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5))
        (deltaX4 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5))
        (dP2' (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
          (dxrrFst y3 y2 y4) (dxrrFst y3 y1 y5))
        (dQ56' (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
          (dxrrFst y3 y2 y4) (dxrrFst y3 y1 y5))

/-- the `y1`-slot derivative of the combo (dirty: rho coefficient + two xrr
chains move simultaneously). -/
theorem taumCombo_hasDerivAt_y1 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4) (hy5 : 0 < y5)
    (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hupV : 0 < upsX 4 4 (xrr y1 y3 y5))
    (hupW : 0 < upsX 4 4 (xrr y1 y2 y6)) :
    HasDerivAt (fun q => taum q y2 y3 y4 y5 y6 + a * dihY q y2 y3 y4 y5 y6)
      (slotDerivY1 a y1 y2 y3 y4 y5 y6) y1 := by
  let _ := hy4; let _ := hy5; let _ := hy6; let _ := hupV; let _ := hupW
  have hv : HasDerivAt (fun q => xrr q y3 y5) (dxrrFst y1 y3 y5) y1 :=
    xrr_hasDerivAt_fst y1 y3 y5 (ne_of_gt hy1) (ne_of_gt hy3)
  have hw : HasDerivAt (fun q => xrr q y2 y6) (dxrrFst y1 y2 y6) y1 :=
    xrr_hasDerivAt_fst y1 y2 y6 (ne_of_gt hy1) (ne_of_gt hy2)
  have hrho : HasDerivAt (fun q => rho q + a) ((25 / 13) * const1) y1 :=
    ((rho_hasDerivAt y1).add (hasDerivAt_const (x := y1) a)).congr_deriv (by ring)
  have hΔu : 0 < deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2)
      (ne_of_gt hy3)]
    positivity
  have hc45 : deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4)
      = deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    unfold deltaX; ring
  have hc46 : deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
      = deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    unfold deltaX; ring
  have hX1 := dihXf_twoChain_56 (xrr y2 y3 y4) (fun q => xrr q y3 y5)
    (fun q => xrr q y2 y6) (dxrrFst y1 y3 y5) (dxrrFst y1 y2 y6) y1 hv hw hΔu
  have hX2 := dihXf_twoChain_45 (xrr y2 y3 y4) (fun q => xrr q y3 y5)
    (fun q => xrr q y2 y6) (dxrrFst y1 y3 y5) (dxrrFst y1 y2 y6) y1 hv hw
    (by rw [hc45]; exact hΔu)
  have hX3 := dihXf_twoChain_46 (xrr y2 y3 y4) (fun q => xrr q y2 y6)
    (fun q => xrr q y3 y5) (dxrrFst y1 y2 y6) (dxrrFst y1 y3 y5) y1 hw hv
    (by rw [hc46]; exact hΔu)
  have hsum := ((((hrho.mul hX1).add ((hasDerivAt_const (x := y1) (rho y2)).mul
    hX2)).add ((hasDerivAt_const (x := y1) (rho y3)).mul hX3)).sub
    (hasDerivAt_const (x := y1) ((1 + const1) * Real.pi)))
  have hsum2 : HasDerivAt
      (fun q => (rho q + a) * dihXf 4 4 4 (xrr y2 y3 y4) (xrr q y3 y5) (xrr q y2 y6)
        + rho y2 * dihXf 4 4 4 (xrr q y3 y5) (xrr q y2 y6) (xrr y2 y3 y4)
        + rho y3 * dihXf 4 4 4 (xrr q y2 y6) (xrr y2 y3 y4) (xrr q y3 y5)
        - (1 + const1) * Real.pi)
      (slotDerivY1 a y1 y2 y3 y4 y5 y6) y1 :=
    hsum.congr_deriv (by simp only [slotDerivY1]; ring)
  refine hsum2.congr_of_eventuallyEq ?_
  have hevΔ : ∀ᶠ q in 𝓝 y1, 0 < deltaY q y2 y3 y4 y5 y6 :=
    (deltaY_cont_slot1 y2 y3 y4 y5 y6).continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hd))
  have hevpos : ∀ᶠ q in 𝓝 y1, 0 < q :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hy1))
      (fun q hq => Set.mem_Ioi.mp hq)
  filter_upwards [hevΔ, hevpos] with q hq hpq
  rw [← pi_add_sol0'']
  exact taumCombo_eq_xrr a q y2 y3 y4 y5 y6 hpq hy2 hy3 hq

/-- the `y3`-slot derivative of the combo. -/
theorem taumCombo_hasDerivAt_y3 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4) (hy5 : 0 < y5)
    (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hupU : 0 < upsX 4 4 (xrr y2 y3 y4)) :
    HasDerivAt (fun q => taum y1 y2 q y4 y5 y6 + a * dihY y1 y2 q y4 y5 y6)
      (slotDerivY3 a y1 y2 y3 y4 y5 y6) y3 := by
  have hu : HasDerivAt (fun q => xrr y2 q y4) (dxrrFst y3 y2 y4) y3 := by
    let _ := hy4; let _ := hy5; let _ := hy6; let _ := hupU
    refine (xrr_hasDerivAt_fst y3 y2 y4 (ne_of_gt hy3) (ne_of_gt hy2)).congr_of_eventuallyEq ?_
    filter_upwards with q
    exact (xrr_sym_p22 q y2 y4).symm
  have hv : HasDerivAt (fun q => xrr y1 q y5) (dxrrFst y3 y1 y5) y3 := by
    refine (xrr_hasDerivAt_fst y3 y1 y5 (ne_of_gt hy3) (ne_of_gt hy1)).congr_of_eventuallyEq ?_
    filter_upwards with q
    exact (xrr_sym_p22 q y1 y5).symm
  have hrho : HasDerivAt (fun q => rho q + a) ((25 / 13) * const1) y3 :=
    ((rho_hasDerivAt y3).add (hasDerivAt_const (x := y3) a)).congr_deriv (by ring)
  have hΔu : 0 < deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2)
      (ne_of_gt hy3)]
    positivity
  have hc45 : deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)
      = deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4) := by
    unfold deltaX; ring
  have hc46 : deltaX 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
      = deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    unfold deltaX; ring
  have hX1 := dihXf_twoChain_45 (xrr y1 y2 y6) (fun q => xrr y2 q y4)
    (fun q => xrr y1 q y5) (dxrrFst y3 y2 y4) (dxrrFst y3 y1 y5) y3 hu hv hΔu
  have hX2 := dihXf_twoChain_46 (xrr y1 y2 y6) (fun q => xrr y1 q y5)
    (fun q => xrr y2 q y4) (dxrrFst y3 y1 y5) (dxrrFst y3 y2 y4) y3 hv hu
    (by rw [← hc45]; exact hΔu)
  have hX3 := dihXf_twoChain_56 (xrr y1 y2 y6) (fun q => xrr y2 q y4)
    (fun q => xrr y1 q y5) (dxrrFst y3 y2 y4) (dxrrFst y3 y1 y5) y3 hu hv
    (by rw [hc46]; exact hΔu)
  have hsum := ((((hasDerivAt_const (x := y3) (rho y1 + a)).mul hX1).add
    ((hasDerivAt_const (x := y3) (rho y2)).mul hX2)).add
    ((rho_hasDerivAt y3).mul hX3)).sub
    (hasDerivAt_const (x := y3) ((1 + const1) * Real.pi))
  have hsum2 : HasDerivAt
      (fun q => (rho y1 + a) * dihXf 4 4 4 (xrr y2 q y4) (xrr y1 q y5) (xrr y1 y2 y6)
        + rho y2 * dihXf 4 4 4 (xrr y1 q y5) (xrr y1 y2 y6) (xrr y2 q y4)
        + rho q * dihXf 4 4 4 (xrr y1 y2 y6) (xrr y2 q y4) (xrr y1 q y5)
        - (1 + const1) * Real.pi)
      (slotDerivY3 a y1 y2 y3 y4 y5 y6) y3 := by
    let _ := hy4; let _ := hy5; let _ := hy6; let _ := hupU
    have hPiSum : ((((fun x => rho y1 + a) *
          (fun z => dihXf 4 4 4 (xrr y2 z y4) (xrr y1 z y5) (xrr y1 y2 y6))) +
        (fun z => rho y2 * dihXf 4 4 4 (xrr y1 z y5) (xrr y1 y2 y6) (xrr y2 z y4))) +
        (fun z => rho z * dihXf 4 4 4 (xrr y1 y2 y6) (xrr y2 z y4) (xrr y1 z y5))) -
        (fun _z => (1 + const1) * Real.pi)
      = fun q => (rho y1 + a) * dihXf 4 4 4 (xrr y2 q y4) (xrr y1 q y5) (xrr y1 y2 y6)
        + rho y2 * dihXf 4 4 4 (xrr y1 q y5) (xrr y1 y2 y6) (xrr y2 q y4)
        + rho q * dihXf 4 4 4 (xrr y1 y2 y6) (xrr y2 q y4) (xrr y1 q y5)
        - (1 + const1) * Real.pi := by
      funext q
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    rw [← hPiSum]
    have h1 : slotDerivY3 a y1 y2 y3 y4 y5 y6
        = (0 * (dihXf 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6))
            + (rho y1 + a) * dxG (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5)
              (xrr y1 y2 y6)) (deltaX4 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5)
              (xrr y1 y2 y6)) (dP2' (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5)
              (dxrrFst y3 y2 y4) (dxrrFst y3 y1 y5)) (dQ45' (xrr y1 y2 y6)
              (xrr y2 y3 y4) (xrr y1 y3 y5) (dxrrFst y3 y2 y4) (dxrrFst y3 y1 y5))
            + (0 * (dihXf 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4))
            + rho y2 * dxG (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6)
              (xrr y2 y3 y4)) (deltaX4 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6)
              (xrr y2 y3 y4)) (dP2' (xrr y1 y2 y6) (xrr y1 y3 y5) (xrr y2 y3 y4)
              (dxrrFst y3 y1 y5) (dxrrFst y3 y2 y4)) (dQ46' (xrr y1 y2 y6)
              (xrr y1 y3 y5) (xrr y2 y3 y4) (dxrrFst y3 y1 y5) (dxrrFst y3 y2 y4)))
            + ((25 / 13) * const1 * (dihXf 4 4 4 (xrr y1 y2 y6) (xrr y2 y3 y4)
              (xrr y1 y3 y5)) + rho y3 * dxG (deltaX 4 4 4 (xrr y1 y2 y6)
              (xrr y2 y3 y4) (xrr y1 y3 y5)) (deltaX4 4 4 4 (xrr y1 y2 y6)
              (xrr y2 y3 y4) (xrr y1 y3 y5)) (dP2' (xrr y1 y2 y6) (xrr y2 y3 y4)
              (xrr y1 y3 y5) (dxrrFst y3 y2 y4) (dxrrFst y3 y1 y5)) (dQ56'
              (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5) (dxrrFst y3 y2 y4)
              (dxrrFst y3 y1 y5)))) - 0 := by
      simp only [slotDerivY3]
      ring
    exact hsum.congr_deriv h1.symm
  refine hsum2.congr_of_eventuallyEq ?_
  have hevΔ : ∀ᶠ q in 𝓝 y3, 0 < deltaY y1 y2 q y4 y5 y6 :=
    (deltaY_cont_slot3 y1 y2 y4 y5 y6).continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hd))
  have hevpos : ∀ᶠ q in 𝓝 y3, 0 < q :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hy3))
      (fun q hq => Set.mem_Ioi.mp hq)
  filter_upwards [hevΔ, hevpos] with q hq hpq
  rw [← pi_add_sol0'']
  exact taumCombo_eq_xrr a y1 y2 q y4 y5 y6 hy1 hy2 hpq hq

/-! ## 5. Equality, magnitude bound, and interval monotonicity wrappers -/

/-- Exact `y1`-slot derivative formula. -/
theorem taumCombo_deriv_eq_y1 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4) (hy5 : 0 < y5)
    (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hupV : 0 < upsX 4 4 (xrr y1 y3 y5))
    (hupW : 0 < upsX 4 4 (xrr y1 y2 y6)) :
    deriv (fun q => taum q y2 y3 y4 y5 y6 + a * dihY q y2 y3 y4 y5 y6) y1
      = slotDerivY1 a y1 y2 y3 y4 y5 y6 :=
  (taumCombo_hasDerivAt_y1 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6 hd
    hupV hupW).deriv

/-- Exact `y3`-slot derivative formula. -/
theorem taumCombo_deriv_eq_y3 (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4) (hy5 : 0 < y5)
    (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hupU : 0 < upsX 4 4 (xrr y2 y3 y4)) :
    deriv (fun q => taum y1 y2 q y4 y5 y6 + a * dihY y1 y2 q y4 y5 y6) y3
      = slotDerivY3 a y1 y2 y3 y4 y5 y6 :=
  (taumCombo_hasDerivAt_y3 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6 hd
    hupU).deriv

/-- `y1`-slot magnitude bound, parametric in the per-point factor bounds the
tree supplies (triangle inequality over the 4-term exact formula). -/
theorem taumCombo_deriv_abs_le_y1 (a y1 y2 y3 y4 y5 y6 : ℝ) (B : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4) (hy5 : 0 < y5)
    (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hupV : 0 < upsX 4 4 (xrr y1 y3 y5))
    (hupW : 0 < upsX 4 4 (xrr y1 y2 y6))
    (hB : |slotDerivY1 a y1 y2 y3 y4 y5 y6| ≤ B) :
    |deriv (fun q => taum q y2 y3 y4 y5 y6 + a * dihY q y2 y3 y4 y5 y6) y1|
      ≤ B := by
  rw [taumCombo_deriv_eq_y1 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6 hd
    hupV hupW]
  exact hB

/-- `y3`-slot magnitude bound, parametric in the per-point factor bounds. -/
theorem taumCombo_deriv_abs_le_y3 (a y1 y2 y3 y4 y5 y6 : ℝ) (B : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4) (hy5 : 0 < y5)
    (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hupU : 0 < upsX 4 4 (xrr y2 y3 y4))
    (hB : |slotDerivY3 a y1 y2 y3 y4 y5 y6| ≤ B) :
    |deriv (fun q => taum y1 y2 q y4 y5 y6 + a * dihY y1 y2 q y4 y5 y6) y3|
      ≤ B := by
  rw [taumCombo_deriv_eq_y3 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6 hd
    hupU]
  exact hB

/-- differentiability of the combo in the `y1` slot on a closed interval. -/
theorem taumCombo_diffOn_y1 (a y2 y3 p q y4 y5 y6 : ℝ)
    (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4) (hy5 : 0 < y5) (hy6 : 0 < y6)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY c y2 y3 y4 y5 y6
      ∧ 0 < upsX 4 4 (xrr c y3 y5) ∧ 0 < upsX 4 4 (xrr c y2 y6)) :
    DifferentiableOn ℝ
      (fun c => taum c y2 y3 y4 y5 y6 + a * dihY c y2 y3 y4 y5 y6) (Set.Icc p q) := by
  let _ := hpq
  intro c hc
  obtain ⟨hdc, huv, huw⟩ := hbox c hc
  exact (HasDerivAt.differentiableAt (taumCombo_hasDerivAt_y1 a c y2 y3 y4 y5 y6
    (lt_of_lt_of_le hp hc.1) hy2 hy3 hy4 hy5 hy6 hdc huv huw)).differentiableWithinAt

/-- differentiability of the combo in the `y3` slot on a closed interval. -/
theorem taumCombo_diffOn_y3 (a y1 y2 p q y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy4 : 0 < y4) (hy5 : 0 < y5) (hy6 : 0 < y6)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 c y4 y5 y6
      ∧ 0 < upsX 4 4 (xrr y2 c y4)) :
    DifferentiableOn ℝ
      (fun c => taum y1 y2 c y4 y5 y6 + a * dihY y1 y2 c y4 y5 y6) (Set.Icc p q) := by
  let _ := y3; let _ := hpq
  intro c hc
  obtain ⟨hdc, huu⟩ := hbox c hc
  exact (HasDerivAt.differentiableAt (taumCombo_hasDerivAt_y3 a y1 y2 c y4 y5 y6
    hy1 hy2 (lt_of_lt_of_le hp hc.1) hy4 hy5 hy6 hdc huu)).differentiableWithinAt

/-- `slotDerivY1 > 0` on the interior of `[p, q]` forces the combo to be
monotone there (`y1` slot). -/
theorem taumCombo_monoOn_y1 (a y1 y2 y3 p q y4 y5 y6 : ℝ)
    (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4) (hy5 : 0 < y5) (hy6 : 0 < y6)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY c y2 y3 y4 y5 y6
      ∧ 0 < upsX 4 4 (xrr c y3 y5) ∧ 0 < upsX 4 4 (xrr c y2 y6))
    (hnum : ∀ c ∈ Set.Ioo p q, 0 < slotDerivY1 a c y2 y3 y4 y5 y6) :
    MonotoneOn (fun c => taum c y2 y3 y4 y5 y6 + a * dihY c y2 y3 y4 y5 y6)
      (Set.Icc p q) := by
  let _ := y1; let _ := hpq
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with heq | hlt
  · rw [heq]
  · have hx0 : 0 < x := lt_of_lt_of_le hp hx.1
    have hsub : Set.Icc x y ⊆ Set.Icc p q := Set.Icc_subset_Icc hx.1 hy.2
    have hbox' : ∀ c ∈ Set.Icc x y, 0 < deltaY c y2 y3 y4 y5 y6
        ∧ 0 < upsX 4 4 (xrr c y3 y5) ∧ 0 < upsX 4 4 (xrr c y2 y6) :=
      fun c hc => hbox c (hsub hc)
    have hdiffIcc : DifferentiableOn ℝ
        (fun c => taum c y2 y3 y4 y5 y6 + a * dihY c y2 y3 y4 y5 y6)
        (Set.Icc x y) := taumCombo_diffOn_y1 a y2 y3 x y y4 y5 y6 hy2 hy3
        hy4 hy5 hy6 hx0 hlt.le hbox'
    refine le_of_lt (mono_lt_of_deriv_pos hlt
      (DifferentiableOn.continuousOn hdiffIcc)
      (fun c hc => (hdiffIcc c (Set.Ioo_subset_Icc_self hc)).mono
        (Set.Ioo_subset_Icc_self))
      (fun c hc => by
        have hc0 : 0 < c := lt_of_le_of_lt hx0.le hc.1
        rw [taumCombo_deriv_eq_y1 a c y2 y3 y4 y5 y6 hc0 hy2 hy3 hy4 hy5 hy6
          (hbox' c (Set.Ioo_subset_Icc_self hc)).1
          (hbox' c (Set.Ioo_subset_Icc_self hc)).2.1
          (hbox' c (Set.Ioo_subset_Icc_self hc)).2.2]
        exact hnum c (Set.Ioo_subset_Ioo hx.1 hy.2 hc)))

/-- `slotDerivY1 < 0` on the interior of `[p, q]` forces the combo to be
antitone there (`y1` slot). -/
theorem taumCombo_antiOn_y1 (a y1 y2 y3 p q y4 y5 y6 : ℝ)
    (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4) (hy5 : 0 < y5) (hy6 : 0 < y6)
    (hp : 0 < p) (hpq : p ≤ q)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY c y2 y3 y4 y5 y6
      ∧ 0 < upsX 4 4 (xrr c y3 y5) ∧ 0 < upsX 4 4 (xrr c y2 y6))
    (hnum : ∀ c ∈ Set.Ioo p q, slotDerivY1 a c y2 y3 y4 y5 y6 < 0) :
    AntitoneOn (fun c => taum c y2 y3 y4 y5 y6 + a * dihY c y2 y3 y4 y5 y6)
      (Set.Icc p q) := by
  let _ := y1; let _ := hpq
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with heq | hlt
  · rw [heq]
  · have hx0 : 0 < x := lt_of_lt_of_le hp hx.1
    have hsub : Set.Icc x y ⊆ Set.Icc p q := Set.Icc_subset_Icc hx.1 hy.2
    have hbox' : ∀ c ∈ Set.Icc x y, 0 < deltaY c y2 y3 y4 y5 y6
        ∧ 0 < upsX 4 4 (xrr c y3 y5) ∧ 0 < upsX 4 4 (xrr c y2 y6) :=
      fun c hc => hbox c (hsub hc)
    have hdiffIcc : DifferentiableOn ℝ
        (fun c => taum c y2 y3 y4 y5 y6 + a * dihY c y2 y3 y4 y5 y6)
        (Set.Icc x y) := taumCombo_diffOn_y1 a y2 y3 x y y4 y5 y6 hy2 hy3
        hy4 hy5 hy6 hx0 hlt.le hbox'
    have hcont : ContinuousOn
        (fun c => taum c y2 y3 y4 y5 y6 + a * dihY c y2 y3 y4 y5 y6)
        (Set.Icc x y) := DifferentiableOn.continuousOn hdiffIcc
    have hdiffIoo : DifferentiableOn ℝ
        (fun c => taum c y2 y3 y4 y5 y6 + a * dihY c y2 y3 y4 y5 y6)
        (Set.Ioo x y) := hdiffIcc.mono (Set.Ioo_subset_Icc_self)
    obtain ⟨c, hc, hcder⟩ := exists_deriv_eq_slope
      (fun c => taum c y2 y3 y4 y5 y6 + a * dihY c y2 y3 y4 y5 y6) hlt hcont
      hdiffIoo
    have hc0 : 0 < c := lt_of_le_of_lt hx0.le hc.1
    have hn := taumCombo_deriv_eq_y1 a c y2 y3 y4 y5 y6 hc0 hy2 hy3 hy4 hy5 hy6
      (hbox' c (Set.Ioo_subset_Icc_self hc)).1
      (hbox' c (Set.Ioo_subset_Icc_self hc)).2.1
      (hbox' c (Set.Ioo_subset_Icc_self hc)).2.2
    have h1 : (taum y y2 y3 y4 y5 y6
        + a * dihY y y2 y3 y4 y5 y6
        - (taum x y2 y3 y4 y5 y6 + a * dihY x y2 y3 y4 y5 y6))
        / (y - x) = slotDerivY1 a c y2 y3 y4 y5 y6 := by
      rw [← hcder, hn]
    have h2 : (taum y y2 y3 y4 y5 y6
        + a * dihY y y2 y3 y4 y5 y6
        - (taum x y2 y3 y4 y5 y6 + a * dihY x y2 y3 y4 y5 y6))
        / (y - x) < 0 := by
      rw [h1]
      exact hnum c (Set.Ioo_subset_Ioo hx.1 hy.2 hc)
    have hyxp : 0 < y - x := by linarith
    rw [div_lt_iff₀ hyxp, zero_mul] at h2
    linarith

end Kepler.Nli.Kc
