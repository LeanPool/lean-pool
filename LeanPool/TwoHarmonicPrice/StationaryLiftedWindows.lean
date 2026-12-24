/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.MidpointMarkovPaths
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Actual rescaled windows of one lifted trajectory -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace C201.AppendixB

variable {d : ℕ} (period : Fin d → ℝ)

theorem continuous_torusTrajectoryShift (a : ℝ≥0) :
    Continuous (torusTrajectoryShift period a) := by
  apply Continuous.prodMk
  · exact
      (continuous_torusTrajectoryPositionEval period).comp
        (continuous_id.prodMk continuous_const)
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change
      Continuous fun p : TorusLiftedTrajectory period × ℝ≥0 => p.1.2.1 (a + p.2) - p.1.2.1 a
    exact
      (continuous_trajectoryIncrementEval period continuous_fst
            (continuous_const.add continuous_snd)).sub
        (continuous_trajectoryIncrementEval period continuous_fst continuous_const)

theorem continuous_torusTrajectoryWindow (a h : ℝ≥0) :
    Continuous (torusTrajectoryWindow period a h) := by
  apply Continuous.prodMk
  · exact
      (continuous_torusTrajectoryPositionEval period).comp
        (continuous_id.prodMk continuous_const)
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change
      Continuous fun p : TorusLiftedTrajectory period × I =>
        p.1.2.1 (a + h * unitInterval.toNNReal p.2) - p.1.2.1 a
    exact
      (continuous_trajectoryIncrementEval period continuous_fst
            (continuous_const.add
              (continuous_const.mul
                (unitInterval.toNNReal_continuous.comp continuous_snd)))).sub
        (continuous_trajectoryIncrementEval period continuous_fst continuous_const)

theorem measurable_torusTrajectoryWindow (a h : ℝ≥0) :
    Measurable (torusTrajectoryWindow period a h) :=
  (continuous_torusTrajectoryWindow period a h).measurable

theorem torusTrajectoryWindow_shift (a h : ℝ≥0) (p : TorusLiftedTrajectory period) :
    torusTrajectoryWindow period 0 h (torusTrajectoryShift period a p) =
      torusTrajectoryWindow period a h p := by
  apply Prod.ext
  · change
      torusTrajectoryPosition period a p +
          liftedPathTorusQuotient period ((torusTrajectoryShift period a p).2.1 0) =
        torusTrajectoryPosition period a p
    rw [(torusTrajectoryShift period a p).2.2, map_zero, add_zero]
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro r
    change
      (p.2.1 (a + (0 + h * unitInterval.toNNReal r)) - p.2.1 a) - (p.2.1 (a + 0) - p.2.1 a) =
        p.2.1 (a + h * unitInterval.toNNReal r) - p.2.1 a
    simp only [zero_add, add_zero, sub_self, sub_zero]

private theorem twice_midpointTime (h : ℝ≥0) :
    (2 * h) * unitInterval.toNNReal midpointTime = h := by
  apply NNReal.eq
  change (2 * (h : ℝ)) * (1 / 2) = (h : ℝ)
  ring

private theorem twice_midpointFutureTime (h : ℝ≥0) (r : I) :
    (2 * h) * unitInterval.toNNReal (midpointFutureTime r) =
      h + h * unitInterval.toNNReal r := by
  apply NNReal.eq
  change
    (((2 * h : ℝ≥0) : ℝ) * ((1 + (r : ℝ)) / 2)) =
      ((h + h * unitInterval.toNNReal r : ℝ≥0) : ℝ)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, unitInterval.coe_toNNReal]
  ring

private theorem twice_midpointPastTime (h : ℝ≥0) (r : I) :
    (2 * h) * unitInterval.toNNReal (midpointPastTime r) =
      h * unitInterval.toNNReal (unitInterval.symm r) := by
  apply NNReal.eq
  change
    (((2 * h : ℝ≥0) : ℝ) * ((1 - (r : ℝ)) / 2)) =
      ((h * unitInterval.toNNReal (unitInterval.symm r) : ℝ≥0) : ℝ)
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq]
  ring

/-- The future leg of [0,2h] is the actual forward physical window [h,2h]. -/
theorem torusTrajectoryWindow_future (h : ℝ≥0) (p : TorusLiftedTrajectory period) :
    let w := torusTrajectoryWindow period 0 (2 * h) p
    (torusPathCenter period w, torusPathFuture period w) =
      torusTrajectoryWindow period h h p := by
  let w := torusTrajectoryWindow period 0 (2 * h) p
  have hmid : w.2.1 midpointTime = p.2.1 h := by
    change p.2.1 (0 + (2 * h) * unitInterval.toNNReal midpointTime) - p.2.1 0 = _
    rw [zero_add, twice_midpointTime, p.2.2, sub_zero]
  apply Prod.ext
  · change
      (p.1 + liftedPathTorusQuotient period (p.2.1 0)) +
          liftedPathTorusQuotient period (w.2.1 midpointTime) =
        p.1 + liftedPathTorusQuotient period (p.2.1 h)
    rw [p.2.2, map_zero, add_zero, hmid]
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro r
    change (midpointFuture w.2).1 r = p.2.1 (h + h * unitInterval.toNNReal r) - p.2.1 h
    rw [midpointFuture_apply, hmid]
    change
      p.2.1 (0 + (2 * h) * unitInterval.toNNReal (midpointFutureTime r)) - p.2.1 0 - p.2.1 h =
        _
    rw [zero_add, twice_midpointFutureTime, p.2.2, sub_zero]

/-- The reversed past leg of [0,2h] is the actual reversal of [0,h]. -/
theorem torusTrajectoryWindow_past (h : ℝ≥0) (p : TorusLiftedTrajectory period) :
    let w := torusTrajectoryWindow period 0 (2 * h) p
    (torusPathCenter period w, torusPathPast period w) =
      reverseTorusLiftedPath period (torusTrajectoryWindow period 0 h p) := by
  let w := torusTrajectoryWindow period 0 (2 * h) p
  let u := torusTrajectoryWindow period 0 h p
  have hmid : w.2.1 midpointTime = p.2.1 h := by
    change p.2.1 (0 + (2 * h) * unitInterval.toNNReal midpointTime) - p.2.1 0 = _
    rw [zero_add, twice_midpointTime, p.2.2, sub_zero]
  have hlast : u.2.1 1 = p.2.1 h := by
    change p.2.1 (0 + h * unitInterval.toNNReal 1) - p.2.1 0 = _
    rw [unitInterval.toNNReal_one, mul_one, zero_add, p.2.2, sub_zero]
  apply Prod.ext
  · change
      w.1 + liftedPathTorusQuotient period (w.2.1 midpointTime) =
        u.1 + liftedPathTorusQuotient period (u.2.1 1)
    rw [hmid, hlast]
    rfl
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro r
    change
      (midpointPast w.2).1 r = (reverseLiftedPath (liftedPathTorusQuotient period) u).2.1 r
    rw [midpointPast_apply, reverseLiftedPath_increment, hmid, hlast]
    change
      p.2.1 (0 + (2 * h) * unitInterval.toNNReal (midpointPastTime r)) - p.2.1 0 - p.2.1 h =
        p.2.1 (0 + h * unitInterval.toNNReal (unitInterval.symm r)) - p.2.1 0 - p.2.1 h
    rw [twice_midpointPastTime]

/-- Stationarity transports the future half uniquely to the duration-h law. -/
theorem torusDuration_future_law (P : Measure (TorusLiftedTrajectory period))
    (hStat : TorusLiftedStationary period P) (h : ℝ≥0) :
    (torusDurationLaw period P (2 * h)).map
        (fun w => (torusPathCenter period w, torusPathFuture period w)) =
      torusDurationLaw period P h := by
  unfold torusDurationLaw
  rw [Measure.map_map
      ((measurable_torusPathCenter period).prodMk (measurable_torusPathFuture period))
      (measurable_torusTrajectoryWindow period 0 (2 * h))]
  calc
    _ = P.map (torusTrajectoryWindow period h h) :=
      Measure.map_congr (Filter.Eventually.of_forall (torusTrajectoryWindow_future period h))
    _ = (P.map (torusTrajectoryShift period h)).map (torusTrajectoryWindow period 0 h) := by
      rw [Measure.map_map (measurable_torusTrajectoryWindow period 0 h)
          (continuous_torusTrajectoryShift period h).measurable]
      exact
        Measure.map_congr
          (Filter.Eventually.of_forall fun p =>
            (torusTrajectoryWindow_shift period h h p).symm)
    _ = _ := by rw [hStat h]

/-- Reversal of the first half is the true duration-h reversed path law. -/
theorem torusDuration_past_law (P : Measure (TorusLiftedTrajectory period)) (h : ℝ≥0) :
    (torusDurationLaw period P (2 * h)).map
        (fun w => (torusPathCenter period w, torusPathPast period w)) =
      (torusDurationLaw period P h).map (reverseTorusLiftedPath period) := by
  unfold torusDurationLaw
  rw [Measure.map_map
      ((measurable_torusPathCenter period).prodMk (measurable_torusPathPast period))
      (measurable_torusTrajectoryWindow period 0 (2 * h)),
    Measure.map_map (measurable_reverseTorusLiftedPath period)
      (measurable_torusTrajectoryWindow period 0 h)]
  exact Measure.map_congr (Filter.Eventually.of_forall (torusTrajectoryWindow_past period h))

/-- The actual physical position at any fixed time has the start law. -/
theorem torusTrajectory_position_hasLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → TorusLiftedTrajectory period) (hξ : Measurable ξ)
    (hStat : TorusLiftedStationary period (μ.map ξ)) (a : ℝ≥0) :
    HasLaw (fun ω => torusTrajectoryPosition period a (ξ ω)) ((μ.map ξ).map Prod.fst) μ := by
  have hx : Measurable (torusTrajectoryPosition period a) :=
    ((continuous_torusTrajectoryPositionEval period).comp
        (continuous_id.prodMk continuous_const)).measurable
  refine ⟨(hx.comp hξ).aemeasurable, ?_⟩
  change μ.map (torusTrajectoryPosition period a ∘ ξ) = _
  rw [← Measure.map_map hx hξ]
  calc
    _ = ((μ.map ξ).map (torusTrajectoryShift period a)).map Prod.fst := by
      exact
        (Measure.map_map continuous_fst.measurable
            (continuous_torusTrajectoryShift period a).measurable).symm
    _ = _ := by rw [hStat a]

end C201.AppendixB
