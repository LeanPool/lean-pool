/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Fast.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.Translation

/-! # Translation of fast-ball events -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FPPFluctuations.Fast

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- Translated fast events (l.470, "the translated event"), with the same probability. -/
theorem isFastEvent_translate (X : Setting.{u} 1) {κ δ r : ℝ} {G : Set X.Ω}
    (hG : IsFastEvent X κ δ r 0 G) (z : Pt 1) :
    ∃ G' : Set X.Ω, IsFastEvent X κ δ r z G' ∧ X.P G' = X.P G := by
  let g := AffineIsometryEquiv.constVAdd ℝ (Pt 1) (-z)
  have hg := Infra.TimeConstant.isProperRigidMotion_translation (-z)
  have hgz : g z = 0 := neg_add_cancel z
  have hball (R : ℝ) : g '' Metric.closedBall z R = Metric.closedBall 0 R := by
    change g.toIsometryEquiv '' Metric.closedBall z R = Metric.closedBall 0 R
    rw [g.toIsometryEquiv.image_closedBall]
    exact congrArg (fun c => Metric.closedBall c R) hgz
  have hmp := X.measurePreserving_act g hg
  refine ⟨X.act g ⁻¹' G, ⟨?_, ?_⟩, hmp.measure_preimage
    ((X.info_le _) _ hG.1).nullMeasurableSet⟩
  · apply Proofs.Gain.measurableSet_info_preimage_act X hg
    rw [hball]
    exact hG.1
  · filter_upwards [hmp.quasiMeasurePreserving.ae hG.2] with ω hω hmem x hx y hy
    have hx' : g x ∈ Metric.closedBall 0 (r + 2) := hball (r + 2) ▸ mem_image_of_mem g hx
    have hy' : g y ∈ Metric.closedBall 0 (r + 2) := hball (r + 2) ▸ mem_image_of_mem g hy
    have h := hω hmem (g x) hx' (g y) hy'
    rw [Infra.TimeConstant.setting_passTime_covariant X g hg, g.isometry.dist_eq] at h
    exact h

end FPPFluctuations.Fast
