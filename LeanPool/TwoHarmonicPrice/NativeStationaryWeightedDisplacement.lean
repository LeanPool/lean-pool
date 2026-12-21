/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.StationaryLiftedWindows
public import LeanPool.TwoHarmonicPrice.NativeStationaryWindowMoment
public import LeanPool.TwoHarmonicPrice.NativeDyadicDisplacement

import Mathlib.Tactic.NormNum

/-! # C201 Appendix B equation (11) for a given stationary weak path law -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace C201.AppendixB

variable {d : ℕ} (period : Fin d → ℝ) (vis : Fin d)

theorem measurable_torusVisibleDisplacement :
    Measurable (torusVisibleDisplacement period vis) :=
  ((continuous_apply vis).comp
      (continuous_basedRealPath_eval continuous_snd continuous_const)).measurable

theorem torusVisibleDisplacement_reverse (p : TorusLiftedPath period) :
    torusVisibleDisplacement period vis (reverseTorusLiftedPath period p) =
      -torusVisibleDisplacement period vis p := by
  change (reverseLiftedPath (liftedPathTorusQuotient period) p).2.1 1 vis = -(p.2.1 1 vis)
  rw [reverseLiftedPath_increment, unitInterval.symm_one, p.2.2, zero_sub]
  rfl

private theorem integrable_torusVisibleDisplacement_sq_reverse
    (P : Measure (TorusLiftedPath period))
    (hP : Integrable (fun p => (torusVisibleDisplacement period vis p) ^ 2) P) :
    Integrable (fun p => (torusVisibleDisplacement period vis p) ^ 2)
      (P.map (reverseTorusLiftedPath period)) := by
  apply
    (integrable_map_measure
        ((measurable_torusVisibleDisplacement period vis).pow_const 2).aestronglyMeasurable
        (measurable_reverseTorusLiftedPath period).aemeasurable).2
  change
    Integrable
      (fun p => (torusVisibleDisplacement period vis (reverseTorusLiftedPath period p)) ^ 2) P
  simpa only [torusVisibleDisplacement_reverse, neg_sq] using hP

/-- The raw second moment under the reversal mixture is exactly the
forward second moment, since the signed displacement reverses. -/
theorem torusPath_unweighted_reversal_mixture (P : Measure (TorusLiftedPath period))
    (hP : Integrable (fun p => (torusVisibleDisplacement period vis p) ^ 2) P) :
    let Q := P.map (reverseTorusLiftedPath period)
    (∫ p,
        (torusVisibleDisplacement period vis p) ^ 2 ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))) =
      ∫ p, (torusVisibleDisplacement period vis p) ^ 2 ∂P := by
  dsimp only
  have hQ := integrable_torusVisibleDisplacement_sq_reverse period vis P hP
  rw [integral_smul_measure, integral_add_measure hP hQ, ENNReal.toReal_ofReal (by norm_num)]
  rw [integral_map (measurable_reverseTorusLiftedPath period).aemeasurable
      hQ.aestronglyMeasurable]
  simp only [torusVisibleDisplacement_reverse, neg_sq, smul_eq_mul]
  ring

theorem torusPathWeightedMoment_le_forward
    (P : Measure (TorusLiftedPath period))
    (hP : Integrable (fun p => (torusVisibleDisplacement period vis p) ^ 2) P) :
    torusPathWeightedMoment period vis P ≤ ∫ p, (torusVisibleDisplacement period vis p)^2 ∂P := by
  let Q := P.map (reverseTorusLiftedPath period)
  let S := ENNReal.ofReal (1 / 2 : ℝ) • (P + Q)
  let g (p : TorusLiftedPath period) := (torusVisibleDisplacement period vis p)^2
  let f (p : TorusLiftedPath period) := midpointWeight (midpointRNLog P Q p) * g p
  have hg : Integrable g S :=
    (hP.add_measure (integrable_torusVisibleDisplacement_sq_reverse period vis P hP)).smul_measure
      ENNReal.ofReal_ne_top
  have hfm : Measurable f :=
    (continuous_midpointWeight.measurable.comp (measurable_midpointRNLog P Q)).mul
      ((measurable_torusVisibleDisplacement period vis).pow_const 2)
  have hfg (p : TorusLiftedPath period) : f p ≤ g p :=
    mul_le_of_le_one_left (sq_nonneg _) (midpointWeight_le_one _)
  have hf : Integrable f S :=
    hg.mono_nonneg hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => mul_nonneg (midpointWeight_nonneg _) (sq_nonneg _))
      (Filter.Eventually.of_forall hfg)
  calc
    torusPathWeightedMoment period vis P = ∫ p, f p ∂S := rfl
    _ ≤ ∫ p, g p ∂S := integral_mono hf hg hfg
    _ = _ := torusPath_unweighted_reversal_mixture period vis P hP

/-- Geometry, stationarity and the actual path-Markov condition give the
literal halved-duration doubling, with the original path and its reversal. -/
theorem torusDurationWeightedMoment_double (P : Measure (TorusLiftedTrajectory period))
    [IsProbabilityMeasure P] (hStat : TorusLiftedStationary period P) (h : ℝ≥0)
    (hm : TorusPathMarkovAtMidpoint period (torusDurationLaw period P (2 * h)))
    (ha :
      torusDurationLaw period P (2 * h) ≪
        (torusDurationLaw period P (2 * h)).map (reverseTorusLiftedPath period))
    (hi :
      Integrable (fun p => (torusVisibleDisplacement period vis p) ^ 2)
        (torusDurationLaw period P h)) :
    torusPathWeightedMoment period vis (torusDurationLaw period P (2 * h)) ≤
      2 * torusPathWeightedMoment period vis (torusDurationLaw period P h) := by
  let D := torusDurationLaw period P (2 * h)
  let H := torusDurationLaw period P h
  have hF := torusDuration_future_law period P hStat h
  have hP := torusDuration_past_law period P h
  change D.map (fun p => (torusPathCenter period p, torusPathFuture period p)) = H at hF
  change
    D.map (fun p => (torusPathCenter period p, torusPathPast period p)) =
      H.map (reverseTorusLiftedPath period) at hP
  have hFi : Integrable (fun p => (torusPathFuture period p).1 1 vis ^ 2) D := by
    apply
      (integrable_map_measure
          ((measurable_torusVisibleDisplacement period vis).pow_const 2).aestronglyMeasurable
          ((measurable_torusPathCenter period).prodMk
              (measurable_torusPathFuture period)).aemeasurable).1
    rwa [hF]
  have hPi : Integrable (fun p => (torusPathPast period p).1 1 vis ^ 2) D := by
    apply
      (integrable_map_measure
          ((measurable_torusVisibleDisplacement period vis).pow_const 2).aestronglyMeasurable
          ((measurable_torusPathCenter period).prodMk
              (measurable_torusPathPast period)).aemeasurable).1
    rw [hP]
    exact integrable_torusVisibleDisplacement_sq_reverse period vis H hi
  have hD := midpointDoubling_markovLiftedPaths period vis D hm ha hPi hFi
  dsimp only at hD
  have hK := (torusMidpoint_future_leg_law period D).trans hF
  have hL := (torusMidpoint_past_leg_law period D).trans hP
  rw [midpointKernelAverage_compProd, hK, hL] at hD
  have hn :
    0 ≤
      (∫ y,
        (∫ a,
            midpointWeight
                (midpointKernelLog (torusMidpointFutureKernel period D)
                  (torusMidpointPastKernel period D) (y, a)) *
              a.1 1
                vis ∂(midpointKernelAverage (torusMidpointFutureKernel period D)
              (torusMidpointPastKernel period D) y)) ^
          2 ∂(D.map (torusPathCenter period))) :=
    integral_nonneg fun _ => sq_nonneg _
  change torusPathWeightedMoment period vis D ≤ 2 * torusPathWeightedMoment period vis H
  apply hD.trans
  change 2 * torusPathWeightedMoment period vis H - _ ≤ _
  exact sub_le_self _ (mul_nonneg (by norm_num) hn)

private theorem toNNReal_twice (t : ℝ) (ht : 0 ≤ t) : (2 * t).toNNReal = 2 * t.toNNReal := by
  apply NNReal.eq
  simp only [Real.coe_toNNReal (2 * t) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht),
    NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal t ht]

/-- The full-path inequality on the given stationary trajectory law, once
the actual forward weak increment provides its bounded-drift moment estimate. -/
theorem torusStationaryPath_weightedDisplacement_of_moment
    (P : Measure (TorusLiftedTrajectory period)) [IsProbabilityMeasure P]
    (hStat : TorusLiftedStationary period P)
    (hMarkov :
      ∀ h : ℝ≥0, 0 < h → TorusPathMarkovAtMidpoint period (torusDurationLaw period P h))
    (hAC :
      ∀ h : ℝ≥0,
        0 < h →
          torusDurationLaw period P h ≪
            (torusDurationLaw period P h).map (reverseTorusLiftedPath period))
    (m B : ℝ)
    (hMoment :
      ∀ h : ℝ≥0,
        0 < h →
          Integrable (fun p => (torusVisibleDisplacement period vis p) ^ 2)
              (torusDurationLaw period P h) ∧
            (∫ p,
                (torusVisibleDisplacement period vis p) ^ 2 ∂(torusDurationLaw period P h)) ≤
              2 * m * (h : ℝ) + 2 * B * Real.sqrt (2 * m) * (h : ℝ) * Real.sqrt (h : ℝ) +
                B ^ 2 * (h : ℝ) ^ 2)
    (s : ℝ≥0) (hs : 0 < s) :
    torusPathWeightedMoment period vis (torusDurationLaw period P s) ≤ 2 * m * (s : ℝ) := by
  let G (t : ℝ) := torusPathWeightedMoment period vis (torusDurationLaw period P t.toNNReal)
  let U (t : ℝ) := 2 * m * t + 2 * B * Real.sqrt (2 * m) * t * Real.sqrt t + B ^ 2 * t ^ 2
  have hd (t : ℝ) (ht : 0 < t) : G (2 * t) ≤ 2 * G t := by
    dsimp only [G]
    rw [toNNReal_twice t ht.le]
    have hp : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have hp₂ : 0 < 2 * t.toNNReal := mul_pos (by norm_num) hp
    exact
      torusDurationWeightedMoment_double period vis P hStat t.toNNReal (hMarkov _ hp₂)
        (hAC _ hp₂) (hMoment _ hp).1
  have hU : ∀ t : ℝ, 0 < t → G t ≤ U t := by
    intro t ht
    have hm := hMoment t.toNNReal (Real.toNNReal_pos.mpr ht)
    exact
      (torusPathWeightedMoment_le_forward period vis _ hm.1).trans
        (by simpa only [Real.coe_toNNReal _ ht.le] using hm.2)
  have hs' : 0 < (s : ℝ) := hs
  have ht (n : ℕ) : 0 < (s : ℝ) / (2 : ℝ) ^ n := div_pos hs' (by positivity)
  have small :
    Tendsto (fun n : ℕ => U ((s : ℝ) / (2 : ℝ) ^ n) / ((s : ℝ) / (2 : ℝ) ^ n)) atTop
      (𝓝 (2 * m)) := by
    refine
      (dyadicDisplacement_drift_majorant (s : ℝ) (2 * m) (2 * B * Real.sqrt (2 * m))
            (B ^ 2)).congr
        ?_
    intro n
    dsimp only [U]
    field_simp [(ht n).ne']
  simpa only [G, Real.toNNReal_coe] using
    dyadicDisplacement_bound G U hs' hd (Filter.Eventually.of_forall fun n => hU _ (ht n))
      small

open _root_.C201.AppendixB.Path

/-- The actual state induced by the original physical space trajectory on
the fixed real interval used by the stochastic-integral verifier. -/
def torusWeakWindowState {Ω : Type*} (ξ : Ω → TorusLiftedTrajectory period) (h : ℝ≥0)
    (t : Icc (0 : ℝ) (h : ℝ)) (ω : Ω) : LiftedPathTorus period :=
  torusTrajectoryPosition period t.1.toNNReal (ξ ω)

/-- Weak increment data on the original probability space. The equation
uses the actual physical start, trajectory, filtration and Brownian driver. -/
structure TorusWeakWindowIncrement {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (ξ : Ω → TorusLiftedTrajectory period)
    (row : LiftedPathTorus period → ι → ℝ) (β : LiftedPathTorus period → ℝ) (h : ℝ≥0) where
  /-- Gives the measurable information for each time of the increment witness. -/
  filtration : Icc (0 : ℝ) (h : ℝ) → MeasurableSpace Ω
  /-- Gives the vector Brownian driver used in the visible displacement. -/
  brownian : Icc (0 : ℝ) (h : ℝ) → Ω → ι → ℝ
  driver : NativeWindowDriverWitness μ filtration brownian
  adapted :
    ∀ t,
      @Measurable Ω (LiftedPathTorus period) (filtration t) _
        (torusWeakWindowState period ξ h t)
  /-- Gives the L² limit of uniform sums for the visible stochastic integral. -/
  noise : Lp ℝ 2 μ
  noiseLimit :
    Tendsto
      (fun n =>
        ∫ ω,
          (nativeUniformWindowSum (NNReal.coe_nonneg h) (torusWeakWindowState period ξ h) row
                brownian (n + 1) ω -
              noise ω) ^
            2 ∂μ)
      atTop (𝓝 0)
  increment :
    ∀ᵐ ω ∂μ,
      torusVisibleDisplacement period vis (torusTrajectoryWindow period 0 h (ξ ω)) =
        nativeWindowDriftIntegral (NNReal.coe_nonneg h) (torusWeakWindowState period ξ h) β
            ω +
          Real.sqrt 2 * noise ω

/-- The checked native stochastic-integral moment bound on the exact
fixed-duration law of the original weak trajectory. -/
theorem torusDuration_weakMoment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → TorusLiftedTrajectory period)
    (hξ : Measurable ξ) (hStat : TorusLiftedStationary period (μ.map ξ))
    (row : LiftedPathTorus period → ι → ℝ)
    (rowMeasurable : ∀ j, Measurable (fun x => row x j)) (C : ℝ) (hC : 0 ≤ C)
    (hCb : ∀ x j, ‖row x j‖ ≤ C) (β : LiftedPathTorus period → ℝ) (βm : Measurable β) (B : ℝ)
    (hB : 0 ≤ B) (hBb : ∀ x, ‖β x‖ ≤ B) (h : ℝ≥0)
    (D : TorusWeakWindowIncrement period vis μ ξ row β h) :
    let m := nativeStationaryRowMobility ((μ.map ξ).map Prod.fst) row
    Integrable (fun p => (torusVisibleDisplacement period vis p) ^ 2)
        (torusDurationLaw period (μ.map ξ) h) ∧
      (∫ p,
          (torusVisibleDisplacement period vis p) ^
            2 ∂(torusDurationLaw period (μ.map ξ) h)) ≤
        2 * m * (h : ℝ) + 2 * B * Real.sqrt (2 * m) * (h : ℝ) * Real.sqrt (h : ℝ) +
          B ^ 2 * (h : ℝ) ^ 2 := by
  classical
  let X := torusWeakWindowState period ξ h
  let π := (μ.map ξ).map (Prod.fst : TorusLiftedTrajectory period → LiftedPathTorus period)
  let Z := torusVisibleDisplacement period vis
  let window := torusTrajectoryWindow period 0 h
  have hXm : Measurable (fun p : Icc (0 : ℝ) (h : ℝ) × Ω => X p.1 p.2) :=
    (continuous_torusTrajectoryPositionEval period).measurable.comp
      ((hξ.comp measurable_snd).prodMk
        ((continuous_real_toNNReal.comp continuous_subtype_val).measurable.comp
          measurable_fst))
  have hπ (t : Icc (0 : ℝ) (h : ℝ)) : HasLaw (X t) π μ :=
    torusTrajectory_position_hasLaw period μ ξ hξ hStat t.1.toNNReal
  have hweak :=
    native_stationary_weak_increment_secondMoment μ π (NNReal.coe_nonneg h) D.filtration
      D.brownian D.driver X row hπ rowMeasurable D.adapted C hC hCb β hXm βm B hB hBb D.noise
      D.noiseLimit (fun ω => Z (window (ξ ω))) D.increment
  have hwin : Measurable window := measurable_torusTrajectoryWindow period 0 h
  have hZ : Measurable (fun p => (Z p) ^ 2) :=
    (measurable_torusVisibleDisplacement period vis).pow_const 2
  dsimp only [torusDurationLaw]
  rw [Measure.map_map hwin hξ]
  exact
    ⟨(integrable_map_measure hZ.aestronglyMeasurable (hwin.comp hξ).aemeasurable).2 hweak.1,
      by
      rw [integral_map (hwin.comp hξ).aemeasurable hZ.aestronglyMeasurable]
      simpa only [Function.comp_apply, sub_zero, π] using hweak.2⟩

/-- Equation (11) for the given stationary weak lifted diffusion. The
remaining comparison premise is absolute continuity against actual reversal. -/
theorem nativeStationaryWeightedDisplacement {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → TorusLiftedTrajectory period) (hξ : Measurable ξ)
    (hStat : TorusLiftedStationary period (μ.map ξ))
    (hMarkov :
      ∀ h : ℝ≥0,
        0 < h → TorusPathMarkovAtMidpoint period (torusDurationLaw period (μ.map ξ) h))
    (hAC :
      ∀ h : ℝ≥0,
        0 < h →
          torusDurationLaw period (μ.map ξ) h ≪
            (torusDurationLaw period (μ.map ξ) h).map (reverseTorusLiftedPath period))
    (row : LiftedPathTorus period → ι → ℝ)
    (rowMeasurable : ∀ j, Measurable (fun x => row x j)) (C : ℝ) (hC : 0 ≤ C)
    (hCb : ∀ x j, ‖row x j‖ ≤ C) (β : LiftedPathTorus period → ℝ) (βm : Measurable β) (B : ℝ)
    (hB : 0 ≤ B) (hBb : ∀ x, ‖β x‖ ≤ B)
    (weak : ∀ h : ℝ≥0, 0 < h → TorusWeakWindowIncrement period vis μ ξ row β h) (s : ℝ≥0)
    (hs : 0 < s) :
    torusPathWeightedMoment period vis (torusDurationLaw period (μ.map ξ) s) ≤
      2 * nativeStationaryRowMobility ((μ.map ξ).map Prod.fst) row * (s : ℝ) :=
  torusStationaryPath_weightedDisplacement_of_moment period vis (μ.map ξ) hStat hMarkov hAC
    (nativeStationaryRowMobility ((μ.map ξ).map Prod.fst) row) B
    (fun h hh =>
      torusDuration_weakMoment period vis μ ξ hξ hStat row rowMeasurable C hC hCb β βm B hB
        hBb h (weak h hh))
    s hs

end C201.AppendixB
