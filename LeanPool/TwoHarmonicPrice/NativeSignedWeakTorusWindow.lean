/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeWeakTrajectoryWindowReadback

import Mathlib.Tactic.Abel

/-! # Shared periodic coefficients and actual signed weak window solutions -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace C201.AppendixB

open _root_.C201.AppendixB.Path

/-- The one set of periodic real coefficients used by both signed weak
equations, the visible mobility, and the inverse-mobility energy. -/
structure NativeWeakTorusCoefficients {d : ℕ} (period : Fin d → ℝ) (ι : Type*)
    [Fintype ι] where
  positivePeriod : ∀ i, 0 < period i
  /-- Gives the periodic part of the lifted drift common to both directions. -/
  beta : (Fin d → ℝ) → Fin d → ℝ
  /-- Gives the periodic current added forward and subtracted in reverse. -/
  current : (Fin d → ℝ) → Fin d → ℝ
  /-- Gives the periodic matrix multiplying the Brownian driver in the lifted SDE. -/
  volatility : (Fin d → ℝ) → Matrix (Fin d) ι ℝ
  betaSmooth : ∀ i, ContDiff ℝ 1 (fun x => beta x i)
  currentSmooth : ∀ i, ContDiff ℝ 1 (fun x => current x i)
  volatilitySmooth : ∀ i j, ContDiff ℝ 1 (fun x => volatility x i j)
  betaPeriodic : ∀ x z, beta (x + nativeRectPeriod period z) = beta x
  currentPeriodic : ∀ x z, current (x + nativeRectPeriod period z) = current x
  volatilityPeriodic : ∀ x z, volatility (x + nativeRectPeriod period z) = volatility x
  positiveMobility : ∀ x, (volatility x * (volatility x).transpose).PosDef

namespace NativeWeakTorusCoefficients

variable {d : ℕ} {period : Fin d → ℝ} {ι : Type*} [Fintype ι]
  (D : NativeWeakTorusCoefficients period ι) (vis : Fin d)

/-- The supplied volatility evaluated at the actual torus state. -/
def row (q : LiftedPathTorus period) : ι → ℝ :=
  D.volatility (nativePrincipalTorusLift period D.positivePeriod q) vis

/-- The visible coordinate of the same forward drift as in the weak SDE. -/
def drift (q : LiftedPathTorus period) : ℝ :=
  nativeLiftSignedDrift .forward D.beta D.current
    (nativePrincipalTorusLift period D.positivePeriod q) vis

private theorem principal_rep_add_period (x : Fin d → ℝ) :
    ∃ z : Fin d → ℤ,
      nativePrincipalTorusLift period D.positivePeriod (liftedPathTorusQuotient period x) =
        x + nativeRectPeriod period z := by
  obtain ⟨z, hz⟩ := nativePrincipalLiftShift_mem_period period D.positivePeriod x
  refine ⟨z, ?_⟩
  rw [← hz, nativePrincipalLiftShift]
  abel

theorem row_quotient (x : Fin d → ℝ) :
    D.row vis (liftedPathTorusQuotient period x) = D.volatility x vis := by
  obtain ⟨z, hz⟩ := D.principal_rep_add_period x
  rw [row, hz, D.volatilityPeriodic]

theorem drift_quotient (x : Fin d → ℝ) :
    D.drift vis (liftedPathTorusQuotient period x) =
      nativeLiftSignedDrift .forward D.beta D.current x vis := by
  obtain ⟨z, hz⟩ := D.principal_rep_add_period x
  rw [drift, hz]
  simp only [nativeLiftSignedDrift, D.betaPeriodic, D.currentPeriodic]

theorem continuous_row (j : ι) : Continuous (fun q => D.row vis q j) := by
  apply (liftedPathTorusQuotient_isOpenQuotientMap period).continuous_comp_iff.1
  change Continuous (fun x => D.row vis (liftedPathTorusQuotient period x) j)
  simpa only [D.row_quotient] using (D.volatilitySmooth vis j).continuous

theorem continuous_drift : Continuous (D.drift vis) := by
  apply (liftedPathTorusQuotient_isOpenQuotientMap period).continuous_comp_iff.1
  change Continuous (fun x => D.drift vis (liftedPathTorusQuotient period x))
  simp only [D.drift_quotient, nativeLiftSignedDrift, NativeCurrentSign.value, one_mul]
  exact (D.betaSmooth vis).continuous.add (D.currentSmooth vis).continuous

theorem row_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ q j, ‖D.row vis q j‖ ≤ C := by
  let _ (i : Fin d) : Fact (0 < period i) := ⟨D.positivePeriod i⟩
  have hc : Continuous (D.row vis) := continuous_pi fun j => D.continuous_row vis j
  obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
  exact
    ⟨max C 0, le_max_right _ _, fun q j =>
      (norm_le_pi_norm (D.row vis q) j).trans ((hC ⟨q, rfl⟩).trans (le_max_left _ _))⟩

theorem drift_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ q, ‖D.drift vis q‖ ≤ B := by
  let _ (i : Fin d) : Fact (0 < period i) := ⟨D.positivePeriod i⟩
  obtain ⟨B, hB⟩ := (isCompact_range (D.continuous_drift vis).norm).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun q => (hB ⟨q, rfl⟩).trans (le_max_left _ _)⟩

/-- Mean visible mobility under the actual stationary torus marginal. -/
def meanMobility (π : Measure (LiftedPathTorus period)) : ℝ :=
  nativeStationaryRowMobility π (D.row vis)

theorem meanMobility_pos (π : Measure (LiftedPathTorus period)) [IsProbabilityMeasure π] :
    0 < D.meanMobility vis π := by
  let _ (i : Fin d) : Fact (0 < period i) := ⟨D.positivePeriod i⟩
  let f (q : LiftedPathTorus period) : ℝ := ∑ j, (D.row vis q j) ^ 2
  have hf : ∀ q, 0 < f q := by
    intro q
    let x := nativePrincipalTorusLift period D.positivePeriod q
    have hp : 0 < (D.volatility x * (D.volatility x).transpose) vis vis :=
      (D.positiveMobility x).diag_pos
    simpa only [f, row, x, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hp
  have hc : Continuous f := continuous_finsetSum _ fun j _ => (D.continuous_row vis j).pow 2
  obtain ⟨K, hK⟩ := (isCompact_range hc.norm).bddAbove
  have hi : Integrable f π :=
    Integrable.of_bound hc.measurable.aestronglyMeasurable K
      (ae_of_all _ fun q => hK ⟨q, rfl⟩)
  change 0 < ∫ q, f q ∂π
  apply (integral_pos_iff_support_of_nonneg (fun q => (hf q).le) hi).2
  have hs : Function.support f = univ := Set.eq_univ_of_forall fun q => (hf q).ne'
  simp [hs]

/-- Inverse-mobility energy averaged against the actual stationary marginal. -/
def meanEnergy (π : Measure (LiftedPathTorus period)) : ℝ :=
  ∫ q, nativeEulerTorusMobilityEnergy period D.current D.volatility q ∂π

theorem meanEnergy_nonneg (π : Measure (LiftedPathTorus period)) : 0 ≤ D.meanEnergy π := by
  apply integral_nonneg
  intro q
  obtain ⟨x, rfl⟩ := (liftedPathTorusQuotient_isOpenQuotientMap period).surjective q
  rw [nativeEulerTorusMobilityEnergy_quotient period D.current D.volatility D.currentPeriodic
      D.volatilityPeriodic]
  exact nativeEulerMobilityEnergy_nonneg _ _ x (D.positiveMobility x)

end NativeWeakTorusCoefficients

/-- Actual weak SDE data on a fixed probability space and physical interval,
with its own filtration, Gaussian driver and real initial state. -/
structure NativeSignedWeakTorusWindow {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {d : ℕ}
    {period : Fin d → ℝ} (P : ProbabilityMeasure Ω) (D : NativeWeakTorusCoefficients period ι)
    (sign : NativeCurrentSign) (h : ℝ≥0) where
  /-- Gives the measurable information available at each time of the weak solution. -/
  filtration : Icc (0 : ℝ) (h : ℝ) → MeasurableSpace Ω
  /-- Gives the vector Brownian driver on the closed time interval. -/
  brownian : Icc (0 : ℝ) (h : ℝ) → Ω → ι → ℝ
  driver : NativeWindowDriverWitness (P : Measure Ω) filtration brownian
  gaussian :
    ∀ s t,
      s ≤ t →
        HasLaw (fun ω j => brownian t ω j - brownian s ω j)
          (Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal ((t : ℝ) - (s : ℝ))))
          (P : Measure Ω)
  brownianContinuous : ∀ᵐ ω ∂(P : Measure Ω), ∀ j, Continuous (fun t => brownian t ω j)
  /-- Gives the initial state of the real-valued lift. -/
  initial : Ω → Fin d → ℝ
  initialMeasurable :
    @Measurable Ω (Fin d → ℝ) (filtration ⟨0, left_mem_Icc.2 (NNReal.coe_nonneg h)⟩) _ initial
  /-- Gives the time-dependent real lift solving the signed weak SDE. -/
  state : Icc (0 : ℝ) (h : ℝ) → Ω → Fin d → ℝ
  solution :
    NativeWindowWeakSolution (P : Measure Ω) (NNReal.coe_nonneg h) filtration brownian
      (nativeLiftSignedDrift sign D.beta D.current) D.volatility initial state

end C201.AppendixB
