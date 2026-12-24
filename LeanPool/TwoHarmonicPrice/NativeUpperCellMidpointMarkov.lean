/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeUpperCellStoppedFuture

/-! # The actual time-changed positive-noise cell is Markov at the midpoint

The theorem concerns the pre-existing conditional laws of the full lifted
past and future under the actual stationary time-changed trajectory measure.
It derives that property from the original recovered Brownian drivers, the
actual bounded inverse-clock stopping time and the literal clock reset.
No Markov certificate, generator statement or replacement law is an input.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Matrix BoundedContinuousFunction unitInterval

namespace C201.AppendixB

/-- Transfer an already proved source conditional-law equality through its
actual measurable path map to the pre-existing midpoint predicate. -/
theorem torusPathMarkovAtMidpoint_of_source {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (period : Fin d → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → TorusLiftedPath period) (hξ : Measurable ξ)
    (hSource :
      (fun ya =>
          condDistrib (torusPathFuture period ∘ ξ)
            (fun ω => (torusPathCenter period (ξ ω), torusPathPast period (ξ ω))) P
            ya) =ᵐ[P.map
          (fun ω => (torusPathCenter period (ξ ω), torusPathPast period (ξ ω)))]
        fun ya =>
        condDistrib (torusPathFuture period ∘ ξ) (torusPathCenter period ∘ ξ) P ya.1) :
    TorusPathMarkovAtMidpoint period (P.map ξ) := by
  let C := torusPathCenter period
  let A := torusPathPast period
  let B := torusPathFuture period
  let CA (p : TorusLiftedPath period) := (C p, A p)
  have hC : Measurable C := measurable_torusPathCenter period
  have hA : Measurable A := measurable_torusPathPast period
  have hB : Measurable B := measurable_torusPathFuture period
  have hCA : Measurable CA := hC.prodMk hA
  have hPair :=
    condDistrib_map (ν := P) (f := ξ) hCA.aemeasurable hB.aemeasurable hξ.aemeasurable
  have hCenter :=
    condDistrib_map (ν := P) (f := ξ) hC.aemeasurable hB.aemeasurable hξ.aemeasurable
  have hMap : (P.map (CA ∘ ξ)).map Prod.fst = P.map (C ∘ ξ) := by
    rw [Measure.map_map measurable_fst (hCA.comp hξ)]
    rfl
  have hLift :
    (fun ya : LiftedPathTorus period × BasedRealPath (Fin d → ℝ) =>
        condDistrib B C (P.map ξ) ya.1) =ᵐ[P.map (CA ∘ ξ)]
      fun ya => condDistrib (B ∘ ξ) (C ∘ ξ) P ya.1 := by
    have hCenter' :
      condDistrib B C (P.map ξ) =ᵐ[(P.map (CA ∘ ξ)).map Prod.fst]
        condDistrib (B ∘ ξ) (C ∘ ξ) P :=
      hMap.symm ▸ hCenter
    exact
      (Measure.tendsto_ae_map (μ := P.map (CA ∘ ξ)) measurable_fst.aemeasurable).eventually
        hCenter'
  change
    condDistrib B CA (P.map ξ) =ᵐ[(P.map ξ).map CA] fun ya => condDistrib B C (P.map ξ) ya.1
  rw [Measure.map_map hCA hξ]
  exact hPair.trans (hSource.trans hLift.symm)

attribute [local instance] upperCellTrajectoryMeasurable

theorem measurable_upperCellMidpointWindow (L : ℝ) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) : Measurable (upperCellMidpointWindow L ρ hc hρ h) :=
  (measurable_torusTrajectoryWindow (upperCellPeriod L) 0 (2 * h)).comp
    (measurable_upperCellTimeChangedTrajectory L ρ hc hρ)

/-- The exact midpoint future law for the actual full lifted window
[0,2h], with no supplied conditional-law or Markov premise. -/
theorem nativeUpperCellTimeChangedTrajectoryLaw_midpointMarkov_double (L : ℝ) [Fact (0 < L)]
    (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (b : ℝ) {mprime eps : ℝ}
    (hm : 0 < mprime) (he : 0 < eps) (h : ℝ≥0) :
    TorusPathMarkovAtMidpoint (upperCellPeriod L)
      (torusDurationLaw (upperCellPeriod L)
        (nativeUpperCellTimeChangedTrajectoryLaw L ρ hc hρ b mprime eps) (2 * h)) := by
  let P := upperCellClockSourceLaw L ρ b mprime eps
  have hP : IsProbabilityMeasure P :=
    upperCellClockSourceLaw_probability L ρ hc hρ b mprime eps
  let ξ := upperCellMidpointWindow L ρ hc hρ h
  let center := torusPathCenter (upperCellPeriod L) ∘ ξ
  let past := torusPathPast (upperCellPeriod L) ∘ ξ
  let future := torusPathFuture (upperCellPeriod L) ∘ ξ
  let Z := upperCellStoppedNoise L b mprime eps ρ hc hρ h
  have hξ : Measurable ξ := measurable_upperCellMidpointWindow L ρ hc hρ h
  have hcenter : Measurable center := (measurable_torusPathCenter _).comp hξ
  have hpast : Measurable past := (measurable_torusPathPast _).comp hξ
  have hfuture : Measurable future := (measurable_torusPathFuture _).comp hξ
  have hZ : Measurable Z := measurable_upperCellStoppedNoise L b mprime eps ρ hc hρ h
  have hNoise :=
    upperCellStoppedNoise_fresh L b hm he ρ hc hρ h (fun p => (center p, past p))
      (measurable_upperCellMidpoint_center_past L b hm he ρ hc hρ h)
  have hReset :
    future =ᵐ[P] fun p =>
      upperCellFutureLegFunctional L b mprime eps ρ hc hρ h (center p, Z p) :=
    ae_of_all _ (upperCellMidpointFuture_reset L b hm he ρ hc hρ h)
  have hSource :=
    Path.native_condDistrib_future_of_independentNoise P center past future Z hcenter hpast
      hfuture hZ (Path.nativeWienerPathLaw (Fin 2)) hNoise.2 hNoise.1
      (upperCellFutureLegFunctional L b mprime eps ρ hc hρ h)
      (measurable_upperCellFutureLegFunctional L b mprime eps ρ hc hρ h) hReset
  have hLaw :
    torusDurationLaw (upperCellPeriod L)
        (nativeUpperCellTimeChangedTrajectoryLaw L ρ hc hρ b mprime eps) (2 * h) =
      P.map ξ := by
    rw [torusDurationLaw, nativeUpperCellTimeChangedTrajectoryLaw,
      Measure.map_map (measurable_torusTrajectoryWindow (upperCellPeriod L) 0 (2 * h))
        (measurable_upperCellTimeChangedTrajectory L ρ hc hρ)]
    rfl
  simpa only [hLaw] using
    torusPathMarkovAtMidpoint_of_source (upperCellPeriod L) P ξ hξ hSource

/-- Every finite actual duration has the native complete-past/complete-future
Markov property at its physical midpoint.  The measure, path observer,
unwrapped lift and conditional distributions are the established ones. -/
theorem nativeUpperCellTimeChangedTrajectoryLaw_midpointMarkov (L : ℝ) [Fact (0 < L)]
    (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (b : ℝ) {mprime eps : ℝ}
    (hm : 0 < mprime) (he : 0 < eps) (h : ℝ≥0) :
    TorusPathMarkovAtMidpoint (upperCellPeriod L)
      (torusDurationLaw (upperCellPeriod L)
        (nativeUpperCellTimeChangedTrajectoryLaw L ρ hc hρ b mprime eps) h) := by
  have hdouble : 2 * (h / 2) = h := by field_simp
  simpa only [hdouble] using
    nativeUpperCellTimeChangedTrajectoryLaw_midpointMarkov_double L ρ hc hρ b hm he (h / 2)

end C201.AppendixB
