/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Moment
public import Mathlib.Topology.Instances.Matrix
import LeanPool.KPZDirectedLandscape.TASEP.TransferTail.Limit
import LeanPool.KPZDirectedLandscape.TASEP.Virtual.Simultaneous
import Mathlib.Probability.ConditionalProbability

/-! Continuity of the normalized moment inverse and cancellation of the finite row rebase. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem bfps_matrix_inverse_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.det ≠ 0) : M⁻¹ = M.det⁻¹ • M.adjugate := by
  let hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  rw [Matrix.nonsing_inv_apply M hu]
  congr 1
  rw [← Ring.inverse_unit hu.unit, hu.unit_spec, Ring.inverse_eq_inv]

open Classical in
private theorem bfps_eventually_rebasedMoment_det_ne_zero {N : ℕ} (t : ℝ≥0)
    (y : Config N) (L : ℤ) (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) :
    ∀ᶠ U : ℤ in atTop, (rebasedMoment L U (bfpsTerminal t y)).det ≠ 0 := by
  have hd := continuous_id.matrix_det.continuousAt.tendsto.comp (tendsto_rebasedMoment t y L hL)
  exact hd.eventually (isOpen_ne.mem_nhds (bfpsMomentLimit_det_ne_zero t y))

open Classical in
theorem tendsto_bfps_rebasedMoment_inverse {N : ℕ} (t : ℝ≥0) (y : Config N) (L : ℤ)
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) :
    Tendsto (fun U : ℤ => (rebasedMoment L U (bfpsTerminal t y))⁻¹) atTop
      (𝓝 (bfpsMomentLimit t y)⁻¹) := by
  have h := tendsto_rebasedMoment t y L hL
  have hd := continuous_id.matrix_det.continuousAt.tendsto.comp h
  have ha := continuous_id.matrix_adjugate.continuousAt.tendsto.comp h
  have hInv := (hd.inv₀ (bfpsMomentLimit_det_ne_zero t y)).smul ha
  rw [bfps_matrix_inverse_apply _ (bfpsMomentLimit_det_ne_zero t y)]
  refine hInv.congr' ?_
  filter_upwards [bfps_eventually_rebasedMoment_det_ne_zero t y L hL] with U hU
  exact (bfps_matrix_inverse_apply _ hU).symm

open Classical in
theorem bfps_rectangle_moment_det {N : ℕ} (L U : ℤ) (g : ℤ → Fin N → ℝ) :
    let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
    ((rectangleB * D⁻¹) * rectangleC g).det = (rebasedMoment L U g).det := by
  dsimp only
  rw [← virtual_rebase_matrix_mul_moment_eq_rebasedMoment, Matrix.det_mul,
    virtual_rebase_matrix_det, one_mul]

open Classical in
theorem bfps_eventually_rectangle_moment_det_ne_zero {N : ℕ} (t : ℝ≥0) (y : Config N) (L : ℤ)
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) :
    ∀ᶠ U : ℤ in atTop,
      let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
      ((rectangleB * D⁻¹) * rectangleC (bfpsTerminal t y)).det ≠ 0 := by
  filter_upwards [bfps_eventually_rebasedMoment_det_ne_zero t y L hL] with U hU
  exact (bfps_rectangle_moment_det L U _).trans_ne hU

open Classical in
/-- Cancel the same row rebase in the moment inverse and in the observation block. -/
theorem bfps_rebased_rectangle_column {N : ℕ} (L U : ℤ) (g : ℤ → Fin N → ℝ) :
    let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
    ((rectangleB * D⁻¹) * rectangleC g)⁻¹ * (rectangleB * D⁻¹) =
      (rebasedMoment L U g)⁻¹ *
        (Matrix.of fun (i : Fin N) (p : RectanglePoint N L U) => virtualPolynomial i p.1 p.2.val)
          := by
  let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
  let X : Matrix (Fin N) (RectanglePoint N L U) ℝ := rectangleB * D⁻¹
  let R := virtualRebaseMatrix N U
  change (X * rectangleC g)⁻¹ * X =
    (rebasedMoment L U g)⁻¹ *
      (Matrix.of fun (i : Fin N) (p : RectanglePoint N L U) => virtualPolynomial i p.1 p.2.val)
  have hR : IsUnit R.det := by
    change IsUnit (virtualRebaseMatrix N U).det
    rw [virtual_rebase_matrix_det]
    exact isUnit_one
  have hm : R * (X * rectangleC g) = rebasedMoment L U g :=
    virtual_rebase_matrix_mul_moment_eq_rebasedMoment N L U g
  have hx : R * X = (Matrix.of fun i p => virtualPolynomial i p.1 p.2.val) :=
    virtual_rebase_matrix_mul_raw N L U
  rw [← hm, ← hx, Matrix.mul_inv_rev, Matrix.mul_assoc (X * rectangleC g)⁻¹]
  exact congrArg (fun Z => (X * rectangleC g)⁻¹ * Z)
    (Matrix.nonsing_inv_mul_cancel_left R X hR).symm

end KPZDirectedLandscape.TASEP
