/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.StationaryLiftedWindows
public import LeanPool.TwoHarmonicPrice.NativeStationaryWeightedDisplacement
public import LeanPool.TwoHarmonicPrice.NativePhysicalFrontierClockLikelihood

/-! # The actual duration-indexed kernels of a single lifted torus trajectory -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace C201.AppendixB

variable {d : ℕ} (period : Fin d → ℝ)

theorem torusDurationForwardKernel_apply (P : Measure (TorusLiftedTrajectory period))
    [IsProbabilityMeasure P] (t : ℝ) :
    torusDurationForwardKernel period P t = torusDurationLaw period P t.toNNReal := by
  rw [torusDurationForwardKernel,
    Kernel.map_apply _ (measurable_torusTrajectoryWindow_duration period), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_torusTrajectoryWindow_duration period) measurable_prodMk_left]
  rfl

theorem torusDurationReverseKernel_apply (P : Measure (TorusLiftedTrajectory period))
    [IsProbabilityMeasure P] (t : ℝ) :
    torusDurationReverseKernel period P t =
      (torusDurationLaw period P t.toNNReal).map (reverseTorusLiftedPath period) := by
  rw [torusDurationReverseKernel,
    Kernel.map_apply _ (measurable_reverseTorusLiftedPath period),
    torusDurationForwardKernel_apply]

theorem torusTrajectoryWindow_zero_start (p : TorusLiftedTrajectory period) :
    (torusTrajectoryWindow period 0 0 p).1 = p.1 := by
  change p.1 + liftedPathTorusQuotient period (p.2.1 0) = p.1
  rw [p.2.2, map_zero, add_zero]

/-- The zero-duration window has zero lift at every normalized time. -/
theorem torusTrajectoryWindow_zero_increment (p : TorusLiftedTrajectory period) (r : I) :
    (torusTrajectoryWindow period 0 0 p).2.1 r = 0 := by
  change p.2.1 (0 + 0 * unitInterval.toNNReal r) - p.2.1 0 = 0
  simp

theorem reverseTorusTrajectoryWindow_zero (p : TorusLiftedTrajectory period) :
    reverseTorusLiftedPath period (torusTrajectoryWindow period 0 0 p) =
      torusTrajectoryWindow period 0 0 p := by
  apply Prod.ext
  · change _ + liftedPathTorusQuotient period ((torusTrajectoryWindow period 0 0 p).2.1 1) = _
    rw [torusTrajectoryWindow_zero_increment, map_zero, add_zero]
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro r
    change
      (reverseLiftedPath (liftedPathTorusQuotient period)
                (torusTrajectoryWindow period 0 0 p)).2.1
          r =
        _
    simp only [reverseLiftedPath_increment, torusTrajectoryWindow_zero_increment, sub_zero]

theorem torusDurationLaw_zero_reverse (P : Measure (TorusLiftedTrajectory period)) :
    (torusDurationLaw period P 0).map (reverseTorusLiftedPath period) =
      torusDurationLaw period P 0 := by
  rw [torusDurationLaw,
    Measure.map_map (measurable_reverseTorusLiftedPath period)
      (measurable_torusTrajectoryWindow period 0 0)]
  congr 1
  funext p
  exact reverseTorusTrajectoryWindow_zero period p

theorem torusDurationLaw_zero_displacement (P : Measure (TorusLiftedTrajectory period))
    (vis : Fin d) :
    ∀ᵐ p ∂torusDurationLaw period P 0, torusVisibleDisplacement period vis p = 0 := by
  unfold torusDurationLaw
  apply
    (ae_map_iff (measurable_torusTrajectoryWindow period 0 0).aemeasurable
        (measurableSet_eq_fun (measurable_torusVisibleDisplacement period vis)
          measurable_const)).2
  exact ae_of_all P fun p => congrFun (torusTrajectoryWindow_zero_increment period p 1) vis

theorem torusDurationReverseKernel_nonpos (P : Measure (TorusLiftedTrajectory period))
    [IsProbabilityMeasure P] {t : ℝ} (ht : t ≤ 0) :
    torusDurationReverseKernel period P t = torusDurationForwardKernel period P t := by
  rw [torusDurationReverseKernel_apply, torusDurationForwardKernel_apply,
    Real.toNNReal_eq_zero.mpr ht, torusDurationLaw_zero_reverse]

end C201.AppendixB
