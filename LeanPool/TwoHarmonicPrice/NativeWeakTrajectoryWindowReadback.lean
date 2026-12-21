/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.NativeStationaryWeightedDisplacement
public import LeanPool.TwoHarmonicPrice.NativeGivenWeakTorusEntropy

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic.Abel

/-! # Literal path coordinates common to the weak entropy and trajectory bounds -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal unitInterval

namespace C201.AppendixB

open _root_.C201.AppendixB.Path

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (period : Fin d → ℝ)

/-- The original native weak path and the trajectory window agree almost
everywhere when they share the physical start and all based real increments. -/
theorem nativeWeakPhysicalWindowPath_eq_torusTrajectoryWindow (μ : Measure Ω)
    (ξ : Ω → TorusLiftedTrajectory period) {h : ℝ≥0} (X : Icc (0 : ℝ) (h : ℝ) → Ω → Fin d → ℝ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (X · ω))
    (hbind : NativeWeakTrajectoryWindowBinding period μ ξ h X) :
    nativeWeakPhysicalWindowPath period (NNReal.coe_nonneg h) X =ᵐ[μ]
      torusTrajectoryWindow period 0 h ∘ ξ := by
  filter_upwards [hcont, hbind] with ω hω hcoords
  apply Prod.ext
  · rw [(nativeWeakPhysicalWindowPath_readback period (NNReal.coe_nonneg h) X ω hω 0).1,
      hcoords.1]
    change (ξ ω).1 = (ξ ω).1 + liftedPathTorusQuotient period ((ξ ω).2.1 0)
    rw [(ξ ω).2.2, map_zero, add_zero]
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro r
    rw [(nativeWeakPhysicalWindowPath_readback period (NNReal.coe_nonneg h) X ω hω r).2,
      hcoords.2]
    have hclock :
      ((nativePolygonalPhysicalClock (NNReal.coe_nonneg h) r : Icc (0 : ℝ) (h : ℝ)) :
            ℝ).toNNReal =
        h * unitInterval.toNNReal r := by
      apply NNReal.eq
      have hnonneg := (nativePolygonalPhysicalClock (NNReal.coe_nonneg h) r).2.1
      rw [Real.coe_toNNReal _ hnonneg, NNReal.coe_mul, unitInterval.coe_toNNReal]
      change 0 + ((h : ℝ) - 0) * (r : ℝ) = (h : ℝ) * (r : ℝ)
      rw [sub_zero, zero_add]
    change
      (ξ ω).2.1
          ((nativePolygonalPhysicalClock (NNReal.coe_nonneg h) r : Icc (0 : ℝ) (h : ℝ)) :
              ℝ).toNNReal =
        (ξ ω).2.1 (0 + h * unitInterval.toNNReal r) - (ξ ω).2.1 0
    rw [hclock, (ξ ω).2.2, zero_add, sub_zero]

/-- The native weak path law is the actual fixed-duration marginal of the
single full trajectory, with no quotient by winding. -/
theorem nativeWeakPhysicalWindowLaw_eq_torusDurationLaw (μ : Measure Ω)
    (ξ : Ω → TorusLiftedTrajectory period) (hξ : Measurable ξ) {h : ℝ≥0}
    (X : Icc (0 : ℝ) (h : ℝ) → Ω → Fin d → ℝ) (hcont : ∀ᵐ ω ∂μ, Continuous (X · ω))
    (hbind : NativeWeakTrajectoryWindowBinding period μ ξ h X) :
    μ.map (nativeWeakPhysicalWindowPath period (NNReal.coe_nonneg h) X) =
      torusDurationLaw period (μ.map ξ) h := by
  rw [Measure.map_congr
      (nativeWeakPhysicalWindowPath_eq_torusTrajectoryWindow period μ ξ X hcont hbind)]
  exact (Measure.map_map (measurable_torusTrajectoryWindow period 0 h) hξ).symm

/-- On that same event the weak lift projects to the physical state at
every date, without asserting pointwise adaptation of its modification. -/
theorem nativeWeakTrajectoryWindowState_ae (μ : Measure Ω)
    (ξ : Ω → TorusLiftedTrajectory period) {h : ℝ≥0} (X : Icc (0 : ℝ) (h : ℝ) → Ω → Fin d → ℝ)
    (hbind : NativeWeakTrajectoryWindowBinding period μ ξ h X) :
    ∀ᵐ ω ∂μ,
      ∀ t, torusWeakWindowState period ξ h t ω = liftedPathTorusQuotient period (X t ω) := by
  filter_upwards [hbind] with ω hω
  intro t
  change
    (ξ ω).1 + liftedPathTorusQuotient period ((ξ ω).2.1 (t : ℝ).toNNReal) =
      liftedPathTorusQuotient period (X t ω)
  rw [← hω.1, ← hω.2 t, map_sub]
  abel

/-- The same path binding supplies the actual stationary torus marginal
required by the weak-path entropy theorem. -/
theorem nativeWeakTrajectoryWindowPosition_hasLaw (μ : Measure Ω)
    (ξ : Ω → TorusLiftedTrajectory period) (hξ : Measurable ξ)
    (hStat : TorusLiftedStationary period (μ.map ξ)) {h : ℝ≥0}
    (X : Icc (0 : ℝ) (h : ℝ) → Ω → Fin d → ℝ)
    (hbind : NativeWeakTrajectoryWindowBinding period μ ξ h X) (t : Icc (0 : ℝ) (h : ℝ)) :
    HasLaw (fun ω => liftedPathTorusQuotient period (X t ω)) ((μ.map ξ).map Prod.fst) μ := by
  exact
    (torusTrajectory_position_hasLaw period μ ξ hξ hStat (t : ℝ).toNNReal).congr
      ((nativeWeakTrajectoryWindowState_ae period μ ξ X hbind).mono fun ω hω => (hω t).symm)

/-- The start marginal of the literal reverse window is the stationary
physical marginal, since this start is the original duration endpoint. -/
theorem nativeReverseDuration_startLaw (μ : Measure Ω) (ξ : Ω → TorusLiftedTrajectory period)
    (hξ : Measurable ξ) (hStat : TorusLiftedStationary period (μ.map ξ)) (h : ℝ≥0) :
    ((torusDurationLaw period (μ.map ξ) h).map (reverseTorusLiftedPath period)).map Prod.fst =
      (μ.map ξ).map Prod.fst := by
  unfold torusDurationLaw
  rw [Measure.map_map measurable_fst (measurable_reverseTorusLiftedPath period),
    Measure.map_map (measurable_fst.comp (measurable_reverseTorusLiftedPath period))
      (measurable_torusTrajectoryWindow period 0 h),
    Measure.map_map
      ((measurable_fst.comp (measurable_reverseTorusLiftedPath period)).comp
        (measurable_torusTrajectoryWindow period 0 h))
      hξ]
  have heq (ω : Ω) :
    (reverseTorusLiftedPath period (torusTrajectoryWindow period 0 h (ξ ω))).1 =
      torusTrajectoryPosition period h (ξ ω) := by
    change
      ((ξ ω).1 + liftedPathTorusQuotient period ((ξ ω).2.1 0)) +
          liftedPathTorusQuotient period
            ((ξ ω).2.1 (0 + h * unitInterval.toNNReal 1) - (ξ ω).2.1 0) =
        (ξ ω).1 + liftedPathTorusQuotient period ((ξ ω).2.1 h)
    simp [(ξ ω).2.2]
  exact
    (Measure.map_congr (Eventually.of_forall heq)).trans
      (torusTrajectory_position_hasLaw period μ ξ hξ hStat h).map_eq

/-- Selecting a measurable event of continuous samples gives an a.e.
measurable actual physical path using only measurable date evaluations. -/
theorem nativeWeakPhysicalWindowPath_aemeasurable (μ : Measure Ω) {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → Fin d → ℝ) (hXm : ∀ t, Measurable (X t))
    (hcont : ∀ᵐ ω ∂μ, Continuous (X · ω)) :
    AEMeasurable (nativeWeakPhysicalWindowPath period ab X) μ := by
  obtain ⟨s, hs, hsm, hsc⟩ := hcont.exists_measurable_mem
  let p (ω : Ω) : C(NativePolygonalClock, Fin d → ℝ) :=
    s.indicator (nativePolygonalLimitPath ab X) ω
  have hm : Measurable p := by
    apply ContinuousMap.measurable_iff_eval.2
    intro r
    have heq : (fun ω => p ω r) = s.indicator (X (nativePolygonalPhysicalClock ab r)) := by
      funext ω
      by_cases hω : ω ∈ s
      · simpa only [p, Set.indicator_of_mem hω] using
          nativePolygonalLimitPath_apply ab X ω (hsc ω hω) r
      · simp [p, hω]
    rw [heq]
    exact (hXm _).indicator hsm
  apply ((measurable_nativePhysicalTorusPath period).comp hm).aemeasurable.congr
  filter_upwards [hs] with ω hω
  simp only [Function.comp_apply, nativeWeakPhysicalWindowPath, p, Set.indicator_of_mem hω]

theorem nativeWeakPhysicalWindowPath_startLaw (μ : Measure Ω) {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → Fin d → ℝ) (hXm : ∀ t, Measurable (X t))
    (hcont : ∀ᵐ ω ∂μ, Continuous (X · ω)) :
    (μ.map (nativeWeakPhysicalWindowPath period ab X)).map Prod.fst =
      μ.map (fun ω => liftedPathTorusQuotient period (X ⟨a, left_mem_Icc.2 ab⟩ ω)) := by
  rw [measurable_fst.aemeasurable.map_map_of_aemeasurable
      (nativeWeakPhysicalWindowPath_aemeasurable period μ ab X hXm hcont)]
  apply Measure.map_congr
  filter_upwards [hcont] with ω hω
  exact (nativeWeakPhysicalWindowPath_readback period ab X ω hω 0).1

end C201.AppendixB
