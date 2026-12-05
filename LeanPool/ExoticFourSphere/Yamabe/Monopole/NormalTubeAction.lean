/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinorLiftLie
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.NearestPoint
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.BundleLinearEquiv
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Lie.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Instantiate the tube theorem for the lifted gauge group. -/

namespace ExoticFourSphere

public section
noncomputable section
namespace Yamabe.Monopole.NormalTube.OrbitModel

open Manifolds
open scoped ContDiff

/-- The action continuous linear map of type `CoveringGaugeGroup →* (Spinor →L[ℝ] Spinor)`. -/
@[expose] def action : CoveringGaugeGroup →* (Spinor →L[ℝ] Spinor) where
  toFun g := (Spinor.gaugeLift0 g).toContinuousLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

theorem action_eq (g : CoveringGaugeGroup) :
    action g = (Spinor.gaugeLift g).toContinuousLinearMap := by
  rw [Spinor.gaugeLift_eq]; rfl

theorem smooth_action : Smooth ⊤ (action : CoveringGaugeGroup → Spinor →L[ℝ] Spinor) := by
  rw [show (action : CoveringGaugeGroup → Spinor →L[ℝ] Spinor) = _ from funext action_eq]
  exact smooth_cle_iff.mp Spinor.gaugeLift.smooth

theorem iso_action (g : CoveringGaugeGroup) : Isometry (action g) := by
  rw [action_eq]
  apply isometry_iff_dist_eq.mpr
  intro x y
  change dist (Spinor.gaugeLift g x) (Spinor.gaugeLift g y) = _
  rw [dist_eq_norm, ← map_sub, Spinor.norm_gaugeLift, dist_eq_norm]

/-- The action and adjoint representation of the cover on spinors and gauge algebra. -/
@[expose] def rep : Representation CoveringGaugeGroup GaugeAlgebra Spinor where
  act := action
  exp := Lie.exp CoveringGaugeGroup
  isometry := iso_action
  continuous := smooth_action.continuous
  smooth := (smooth_action.comp (Lie.smooth_exp CoveringGaugeGroup)).contDiff
  exp_add_smul := Lie.exp_add_smul CoveringGaugeGroup
  exp_open := le_of_eq (Lie.map_exp_nhds CoveringGaugeGroup).symm

theorem rep_diff (x : Spinor) (T : GaugeAlgebra) :
    rep.differential x T = Spinor.act T x := by
  have eqn (U : GaugeAlgebra) : rep.act (rep.exp U) = NormedSpace.exp (Spinor.act U) := by
    change action (Lie.exp CoveringGaugeGroup U) = _
    rw [action_eq, Spinor.gaugeLift_exp]
  have hd := rep.hasDerivAt_flow x T 0
  rw [zero_smul, rep.exp_zero, rep.act_one] at hd
  simp_rw [eqn, map_smul] at hd
  apply hd.unique
  have h := (hasDerivAt_exp_smul_const (Spinor.act T) (0:ℝ)).clm_apply (hasDerivAt_const _ x)
  simpa using! h

end Yamabe.Monopole.NormalTube.OrbitModel

end

end

end ExoticFourSphere
