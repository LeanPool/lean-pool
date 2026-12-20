/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalTrajectory

/-! # Native Physical Midpoint -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

instance law_prob [IsProbabilityMeasure R.ν] : IsProbabilityMeasure (law R) :=
  (Measure.isProbabilityMeasure_map_iff (tm R).aemeasurable).2 inferInstance

/-- Takes the initial physical path window of twice the specified duration. -/
def win (h : ℝ≥0) :=
  torusTrajectoryWindow p 0 (2 * h) ∘ traj R
theorem wm (h : ℝ≥0) : Measurable (win R h) :=
  (measurable_torusTrajectoryWindow p 0 (2 * h)).comp (tm R)
theorem leg (h : ℝ≥0) (x : World ι) (r : I) :
    (win R h x).2.1 r = vec (move R (2 * h * unitInterval.toNNReal r) x) := by
  change vec (move R (0 + 2 * h * unitInterval.toNNReal r) x) - vec (move R 0 x) = _
  rw [zero_add, move_zero, vz, sub_zero]
theorem half (h : ℝ≥0) : 2 * h * unitInterval.toNNReal midpointTime = h := by
  apply NNReal.eq
  change (2 * (h : ℝ)) * (1 / 2) = (h : ℝ)
  ring

theorem center (h : ℝ≥0) (x : World ι) :
    torusPathCenter p (win R h x) = torusTrajectoryPosition p h (traj R x) := by
  change
    torusTrajectoryPosition p 0 (traj R x) +
        liftedPathTorusQuotient p ((win R h x).2.1 midpointTime) =
      _
  rw [leg, half]
  change
    (traj R x).1 + liftedPathTorusQuotient p (vec (move R 0 x)) +
        liftedPathTorusQuotient p (vec (move R h x)) =
      _
  rw [move_zero, vz, map_zero, add_zero]
  rfl

theorem retained (h : ℝ≥0) :
    Measurable[filtration R h]
      (fun x => (torusPathCenter p (win R h x), torusPathPast p (win R h x))) := by
  apply Measurable.prodMk
  · simp_rw [center, position]
    exact
      (continuous_liftedPathTorusQuotient p).measurable.comp (vc.measurable.comp (X_ad R h))
  · have hclosed : IsClosed {g : C(I, Fin 3 → ℝ) | g 0 = 0} :=
      isClosed_eq (continuous_eval_const 0) continuous_const
    have hemb :
      MeasurableEmbedding (Subtype.val : BasedRealPath (Fin 3 → ℝ) → C(I, Fin 3 → ℝ)) :=
      (Topology.IsClosedEmbedding.subtypeVal hclosed).measurableEmbedding
    let : MeasurableSpace (World ι) := filtration R h
    apply hemb.measurable_comp_iff.mp
    apply ContinuousMap.measurable_iff_eval.mpr
    intro r
    change Measurable[filtration R h] (fun x => (midpointPast (win R h x).2).1 r)
    simp_rw [midpointPast_apply, leg, half]
    have a : 2 * h * unitInterval.toNNReal (midpointPastTime r) ≤ h := by
      apply NNReal.coe_le_coe.mp
      change 2 * (h : ℝ) * ((1 - (r : ℝ)) / 2) ≤ (h : ℝ)
      nlinarith [mul_nonneg h.coe_nonneg r.2.1]
    exact
      (vc.measurable.comp ((move_ad R _).mono ((filtration R).mono a) le_rfl)).sub
        (vc.measurable.comp (move_ad R h))

/-- Builds the lifted path leg after restarting from a torus point and noise tail. -/
def resetLeg (h : ℝ≥0) (z : LiftedPathTorus p × Tail ι) :=
  (torusTrajectoryWindow p 0 h (traj R (pack (dec z.1, z.2)))).2
theorem reset_m (h : ℝ≥0) : Measurable (resetLeg R h) :=
  measurable_snd.comp
    ((measurable_torusTrajectoryWindow p 0 h).comp
      ((tm R).comp (pack_m.comp ((dc.measurable.comp measurable_fst).prodMk measurable_snd))))

theorem future (h : ℝ≥0) (x : World ι) :
    torusPathFuture p (win R h x) =
      resetLeg R h (torusPathCenter p (win R h x), resume R h x) := by
  rw [center, resetLeg]
  simp only [proj_position, ← reset R]
  apply Subtype.ext
  apply ContinuousMap.ext
  intro r
  have a :
    2 * h * unitInterval.toNNReal (midpointFutureTime r) = h + h * unitInterval.toNNReal r := by
    apply NNReal.eq
    change 2 * (h : ℝ) * ((1 + (r : ℝ)) / 2) = (h : ℝ) + (h : ℝ) * (r : ℝ)
    ring
  change
    (midpointFuture (win R h x).2).1 r =
      vec (move R (0 + h * unitInterval.toNNReal r) (process R h x)) -
        vec (move R 0 (process R h x))
  rw [midpointFuture_apply, leg, leg, a, half, move_cocycle, vadd, add_sub_cancel_left,
    zero_add, move_zero, vz, sub_zero]

theorem markov [a : IsProbabilityMeasure R.ν] (s : ℝ≥0) :
    TorusPathMarkovAtMidpoint p (torusDurationLaw p (law R) s) := by
  suffices ∀ h, TorusPathMarkovAtMidpoint p (torusDurationLaw p (law R) (2 * h)) by
    simpa only [show 2 * (s / 2) = s by field_simp] using this (s / 2)
  intro h
  have eq : torusDurationLaw p (law R) (2 * h) = R.ν.map (win R h) :=
    Measure.map_map (measurable_torusTrajectoryWindow p 0 _) (tm R)
  obtain ⟨hi, hl⟩ := restart R a h
  have k :=
    native_condDistrib_future_of_independentNoise R.ν (torusPathCenter p ∘ win R h)
      (torusPathPast p ∘ win R h) (torusPathFuture p ∘ win R h) (resume R h)
      ((measurable_torusPathCenter p).comp (wm R h))
      ((measurable_torusPathPast p).comp (wm R h))
      ((measurable_torusPathFuture p).comp (wm R h)) (resume_m R h) (fresh ι) hl
      (fun b c hb hc => hi b c ((retained R h).comap_le b hb) hc) (resetLeg R h) (reset_m R h)
      (ae_of_all _ (future R h))
  simpa only [eq] using torusPathMarkovAtMidpoint_of_source p R.ν _ (wm R h) k

end Actual
end C201.AppendixB.Selector.Common.Restart
