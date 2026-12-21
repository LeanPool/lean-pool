/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedWeakTorusWindow

/-! # Actual stationary window KL and moment estimates from signed weak SDEs -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace C201.AppendixB

open _root_.C201.AppendixB.Path

variable {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι]
  {d : ℕ} {period : Fin d → ℝ}

/-- The minus weak solution represents the literal reversal of this window.
Its initial torus law is derived from the forward endpoint and stationarity. -/
theorem nativeStationarySignedWeakTorusWindow_klDiv (P : ProbabilityMeasure Ω)
    (Q : ProbabilityMeasure Ξ) (ξ : Ω → TorusLiftedTrajectory period) (hξ : Measurable ξ)
    (hStat : TorusLiftedStationary period ((P : Measure Ω).map ξ))
    (D : NativeWeakTorusCoefficients period ι) {h : ℝ≥0} (hh : 0 < h)
    (F : NativeSignedWeakTorusWindow P D .forward h)
    (R : NativeSignedWeakTorusWindow Q D .reversed h)
    (hBind : NativeWeakTrajectoryWindowBinding period (P : Measure Ω) ξ h F.state)
    (hReverse :
      (Q : Measure Ξ).map
          (nativeWeakPhysicalWindowPath period (NNReal.coe_nonneg h) R.state) =
        (torusDurationLaw period ((P : Measure Ω).map ξ) h).map
          (reverseTorusLiftedPath period)) :
    klDiv (torusDurationLaw period ((P : Measure Ω).map ξ) h)
        ((torusDurationLaw period ((P : Measure Ω).map ξ) h).map
          (reverseTorusLiftedPath period)) ≤
      ENNReal.ofReal (D.meanEnergy (((P : Measure Ω).map ξ).map Prod.fst) * (h : ℝ)) := by
  let a : (0 : ℝ) ≤ (h : ℝ) := NNReal.coe_nonneg h
  let l : Icc (0 : ℝ) (h : ℝ) := ⟨0, left_mem_Icc.2 a⟩
  let π := ((P : Measure Ω).map ξ).map (Prod.fst : TorusLiftedTrajectory period → _)
  let q := liftedPathTorusQuotient period
  have hπ (t : Icc (0 : ℝ) (h : ℝ)) : HasLaw (fun ω => q (F.state t ω)) π (P : Measure Ω) :=
    nativeWeakTrajectoryWindowPosition_hasLaw period (P : Measure Ω) ξ hξ hStat F.state hBind
      t
  have hForward :=
    nativeWeakPhysicalWindowLaw_eq_torusDurationLaw period (P : Measure Ω) ξ hξ F.state
      F.solution.continuous hBind
  have hReverseStart : (Q : Measure Ξ).map (fun ω => q (R.state l ω)) = π :=
    calc
      _ =
          ((Q : Measure Ξ).map (nativeWeakPhysicalWindowPath period a R.state)).map
            Prod.fst :=
        (nativeWeakPhysicalWindowPath_startLaw period (Q : Measure Ξ) a R.state
            (fun t => (R.solution.adapted t).mono (R.driver.pastLe t) le_rfl)
            R.solution.continuous).symm
      _ = π := by
        rw [hReverse, nativeReverseDuration_startLaw period (P : Measure Ω) ξ hξ hStat h]
  have hSameStart :
    (P : Measure Ω).map (fun ω => q (F.state l ω)) =
      (Q : Measure Ξ).map (fun ω => q (R.state l ω)) :=
    (hπ l).map_eq.trans hReverseStart.symm
  have hEntropy :=
    nativeStationaryWindowWeakSolution_torus_klDiv_le_energy P Q hh F.filtration R.filtration
      F.brownian R.brownian F.driver R.driver F.gaussian R.gaussian F.brownianContinuous
      R.brownianContinuous D.beta D.current D.volatility F.initial R.initial
      F.initialMeasurable R.initialMeasurable F.state R.state F.solution R.solution period
      D.positivePeriod D.betaSmooth D.currentSmooth D.volatilitySmooth D.betaPeriodic
      D.currentPeriodic D.volatilityPeriodic D.positiveMobility π hπ hSameStart
  have hReverse' :
    (Q : Measure Ξ).map (nativeWeakPhysicalWindowPath period a R.state) =
      ((P : Measure Ω).map (nativeWeakPhysicalWindowPath period a F.state)).map
        (reverseTorusLiftedPath period) := by
    rw [hForward]
    exact hReverse
  have hKL := (hEntropy.2 hReverse').1
  change
    klDiv ((P : Measure Ω).map (nativeWeakPhysicalWindowPath period a F.state))
        (((P : Measure Ω).map (nativeWeakPhysicalWindowPath period a F.state)).map
          (reverseTorusLiftedPath period)) ≤
      _ at hKL
  rw [hForward] at hKL
  simpa only [NNReal.coe_zero, sub_zero, mul_comm (h : ℝ),
    NativeWeakTorusCoefficients.meanEnergy, π] using hKL

omit [MeasurableSpace Ω] in
private theorem nativePrefixUniformSum_right {S : Type*} {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → S) (W : Icc a b → Ω → ι → ℝ) (row : S → ι → ℝ) (n : ℕ) (ω : Ω) :
    nativePrefixUniformSum ab X row W ⟨b, right_mem_Icc.2 ab⟩ n ω =
      nativeUniformWindowSum ab X row W n ω := by
  have inc (s : Icc a b) :
    nativeWindowTimeInclusion ⟨a, left_mem_Icc.2 ab⟩ ⟨b, right_mem_Icc.2 ab⟩ s = s :=
    Subtype.ext rfl
  simp only [nativePrefixUniformSum, nativeUniformWindowSum, nativeWindowRestriction,
    Function.comp_apply, inc]

/-- The visible small-time moment uses the actual normalized clock window.
The stochastic part is computed on the adapted native weak state. The
bounded drift is evaluated on the physical trajectory and agrees a.e. -/
theorem nativeStationarySignedWeakTorusWindow_moment (P : ProbabilityMeasure Ω)
    (ξ : Ω → TorusLiftedTrajectory period) (hξ : Measurable ξ)
    (hStat : TorusLiftedStationary period ((P : Measure Ω).map ξ))
    (D : NativeWeakTorusCoefficients period ι) (vis : Fin d) (C : ℝ) (hC : 0 ≤ C)
    (hCb : ∀ q j, ‖D.row vis q j‖ ≤ C) (B : ℝ) (hB : 0 ≤ B) (hBb : ∀ q, ‖D.drift vis q‖ ≤ B)
    {h : ℝ≥0} (F : NativeSignedWeakTorusWindow P D .forward h)
    (hBind : NativeWeakTrajectoryWindowBinding period (P : Measure Ω) ξ h F.state) :
    let m := D.meanMobility vis (((P : Measure Ω).map ξ).map Prod.fst)
    Integrable (fun p => (torusVisibleDisplacement period vis p) ^ 2)
        (torusDurationLaw period ((P : Measure Ω).map ξ) h) ∧
      (∫ p,
          (torusVisibleDisplacement period vis p) ^
            2 ∂(torusDurationLaw period ((P : Measure Ω).map ξ) h)) ≤
        2 * m * (h : ℝ) + 2 * B * Real.sqrt (2 * m) * (h : ℝ) * Real.sqrt (h : ℝ) +
          B ^ 2 * (h : ℝ) ^ 2 := by
  let a : (0 : ℝ) ≤ (h : ℝ) := NNReal.coe_nonneg h
  let r : Icc (0 : ℝ) (h : ℝ) := ⟨h, right_mem_Icc.2 a⟩
  let l : Icc (0 : ℝ) (h : ℝ) := ⟨0, left_mem_Icc.2 a⟩
  let π := ((P : Measure Ω).map ξ).map (Prod.fst : TorusLiftedTrajectory period → _)
  let m := D.meanMobility vis π
  let q := liftedPathTorusQuotient period
  let X (t : Icc (0 : ℝ) (h : ℝ)) (ω : Ω) := q (F.state t ω)
  let T := torusWeakWindowState period ξ h
  let Z (ω : Ω) :=
    torusVisibleDisplacement period vis (torusTrajectoryWindow period 0 h (ξ ω))
  have hπ (t : Icc (0 : ℝ) (h : ℝ)) : HasLaw (X t) π (P : Measure Ω) :=
    nativeWeakTrajectoryWindowPosition_hasLaw period (P : Measure Ω) ξ hξ hStat F.state hBind
      t
  have hm (j : ι) : Measurable (fun x => D.row vis x j) := (D.continuous_row vis j).measurable
  have hAdapt (t : Icc (0 : ℝ) (h : ℝ)) (j : ι) :
    @Measurable Ω ℝ (F.filtration t) _ (fun ω => D.row vis (X t ω) j) :=
    (hm j).comp
      ((continuous_liftedPathTorusQuotient period).measurable.comp (F.solution.adapted t))
  have hTm : Measurable (fun p : Icc (0 : ℝ) (h : ℝ) × Ω => T p.1 p.2) :=
    (continuous_torusTrajectoryPositionEval period).measurable.comp
      ((hξ.comp measurable_snd).prodMk
        ((continuous_real_toNNReal.comp continuous_subtype_val).measurable.comp
          measurable_fst))
  have hDriftm : Measurable (D.drift vis) := (D.continuous_drift vis).measurable
  obtain ⟨u, hu, _⟩ := F.solution.equation r vis
  have hSum (n : ℕ) (ω : Ω) :
    nativePrefixUniformSum a F.state (fun x => D.volatility x vis) F.brownian r n ω =
      nativeUniformWindowSum a X (D.row vis) F.brownian n ω := by
    rw [nativePrefixUniformSum_right]
    simp only [nativeUniformWindowSum, X, q, D.row_quotient]
  have hu' :
    Tendsto
      (fun n =>
        ∫ ω,
          (nativeUniformWindowSum a X (D.row vis) F.brownian (n + 1) ω - u ω) ^
            2 ∂(P : Measure Ω))
      atTop (𝓝 0) :=
    by simpa only [hSum] using hu.1
  have hVariance : (∫ ω, (u ω) ^ 2 ∂(P : Measure Ω)) = m * (h : ℝ) := by
    simpa only [m, NativeWeakTorusCoefficients.meanMobility, sub_zero] using
      native_stationary_uniform_limit_secondMoment (P : Measure Ω) π a F.filtration F.brownian
        F.driver X (D.row vis) hπ hm hAdapt C hC hCb u hu'
  have hLeft :=
    nativeWindowWeakSolution_at_left (P : Measure Ω) a F.filtration F.brownian
      (nativeLiftSignedDrift .forward D.beta D.current) D.volatility F.initial F.state
      F.solution
  have hState := nativeWeakTrajectoryWindowState_ae period (P : Measure Ω) ξ F.state hBind
  have hEq :
    ∀ᵐ ω ∂(P : Measure Ω),
      Z ω = nativeWindowDriftIntegral a T (D.drift vis) ω + Real.sqrt 2 * u ω := by
    filter_upwards [hBind, hState, hLeft, hu.2] with ω hω hT h₀ heq
    have hΔ : Z ω = F.state r ω vis - F.state l ω vis := by
      change
        ((ξ ω).2.1 (0 + h * unitInterval.toNNReal 1) - (ξ ω).2.1 0) vis =
          F.state r ω vis - F.state l ω vis
      rw [unitInterval.toNNReal_one, mul_one, zero_add, (ξ ω).2.2, sub_zero]
      simpa only [Pi.sub_apply, r, Real.toNNReal_coe] using (congrFun (hω.2 r) vis).symm
    have hDrift :
      nativePrefixDriftIntegral a F.state
          (fun x => nativeLiftSignedDrift .forward D.beta D.current x vis) r ω =
        nativeWindowDriftIntegral a T (D.drift vis) ω := by
      unfold nativePrefixDriftIntegral nativeWindowDriftIntegral
      apply intervalIntegral.integral_congr
      intro t _
      let s := projIcc 0 (h : ℝ) a t
      change
        nativeLiftSignedDrift .forward D.beta D.current (F.state s ω) vis =
          D.drift vis (T s ω)
      rw [show T s ω = q (F.state s ω) from hT s]
      exact (D.drift_quotient vis (F.state s ω)).symm
    rw [hΔ, show F.state l ω = F.initial ω from h₀, heq, hDrift]
  have hAbound (ω : Ω) : ‖nativeWindowDriftIntegral a T (D.drift vis) ω‖ ≤ B * (h : ℝ) := by
    simpa only [sub_zero] using nativeWindowDriftIntegral_norm_le a T (D.drift vis) B hBb ω
  have hWeak :=
    native_weak_increment_secondMoment_of_noise_variance (P : Measure Ω) a
      (D.meanMobility_pos vis π).le hB (nativeWindowDriftIntegral a T (D.drift vis))
      (nativeWindowDriftIntegral_measurable a T (D.drift vis) hTm hDriftm) hAbound u hVariance
      Z hEq
  let win := torusTrajectoryWindow period 0 h
  have hWin : Measurable win := measurable_torusTrajectoryWindow period 0 h
  have hZ : Measurable (fun p => (torusVisibleDisplacement period vis p) ^ 2) :=
    (measurable_torusVisibleDisplacement period vis).pow_const 2
  dsimp only [torusDurationLaw]
  rw [Measure.map_map hWin hξ]
  refine
    ⟨(integrable_map_measure hZ.aestronglyMeasurable (hWin.comp hξ).aemeasurable).2 hWeak.1,
      ?_⟩
  rw [integral_map (hWin.comp hξ).aemeasurable hZ.aestronglyMeasurable]
  exact hWeak.2

end C201.AppendixB
