/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedWeakTorusWindowBounds
public import LeanPool.TwoHarmonicPrice.NativeTorusWindowFrontier

/-! # Appendix B lower frontier from actual given stationary signed weak SDEs -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace C201.AppendixB

open _root_.C201.AppendixB.Path

variable {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι] {d : ℕ}
  {period : Fin d → ℝ} {vis : Fin d}

/-- A stationary Markov physical trajectory with actual signed weak
representations of its forward and reversed windows. The minus windows
may use a different probability space and real initial lift. -/
structure NativeStationarySignedWeakTorus (Ω Ξ ι : Type*) [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [Fintype ι] {d : ℕ} (period : Fin d → ℝ) (vis : Fin d) where
  visiblePeriod : period vis = 2 * Real.pi
  /-- Specifies the common periodic drift and volatility data for both time directions. -/
  coefficients : NativeWeakTorusCoefficients period ι
  /-- Gives the probability measure for the forward physical trajectory. -/
  probability : ProbabilityMeasure Ω
  /-- Gives the probability measure for the reversed weak solutions. -/
  reverseProbability : ProbabilityMeasure Ξ
  /-- Assigns each forward sample its initial torus point and lifted path. -/
  trajectory : Ω → TorusLiftedTrajectory period
  trajectoryMeasurable : Measurable trajectory
  stationary : TorusLiftedStationary period ((probability : Measure Ω).map trajectory)
  markov :
    ∀ h : ℝ≥0,
      0 < h →
        TorusPathMarkovAtMidpoint period
          (torusDurationLaw period ((probability : Measure Ω).map trajectory) h)
  /-- Provides the forward weak solution on each positive-duration interval. -/
  forward : ∀ h : ℝ≥0, 0 < h → NativeSignedWeakTorusWindow probability coefficients .forward h
  /-- Provides the reversed weak solution on each positive-duration interval. -/
  reversed :
    ∀ h : ℝ≥0, 0 < h → NativeSignedWeakTorusWindow reverseProbability coefficients .reversed h
  forwardBinding :
    ∀ h hh,
      NativeWeakTrajectoryWindowBinding period (probability : Measure Ω) trajectory h
        (forward h hh).state
  reverseLaw :
    ∀ h hh,
      (reverseProbability : Measure Ξ).map
          (nativeWeakPhysicalWindowPath period (NNReal.coe_nonneg h) (reversed h hh).state) =
        (torusDurationLaw period ((probability : Measure Ω).map trajectory) h).map
          (reverseTorusLiftedPath period)

namespace NativeStationarySignedWeakTorus

variable (D : NativeStationarySignedWeakTorus Ω Ξ ι period vis)

/-- The one original law of the full physical trajectory. -/
abbrev law : Measure (TorusLiftedTrajectory period) :=
  (D.probability : Measure Ω).map D.trajectory

/-- The stationary physical torus marginal. -/
abbrev stationaryLaw : Measure (LiftedPathTorus period) :=
  D.law.map Prod.fst

/-- Averages the visible diagonal of the mobility over the stationary torus law. -/
def mobility : ℝ :=
  D.coefficients.meanMobility vis D.stationaryLaw

/-- Averages the inverse-mobility quadratic energy of the current. -/
def energy : ℝ :=
  D.coefficients.meanEnergy D.stationaryLaw

/-- Gives the clock-averaged correlation of the visible angle at harmonic n. -/
def clockCorrelation (n : ℕ) : ℝ :=
  torusDurationClockCorrelation period vis D.law n

theorem mobility_pos : 0 < D.mobility :=
  D.coefficients.meanMobility_pos vis D.stationaryLaw

/-- The native KL of each actual physical duration marginal against its
literal reversal is bounded by duration times stationary energy. -/
theorem windowKL (h : ℝ≥0) (hh : 0 < h) :
    klDiv (torusDurationLaw period D.law h)
        ((torusDurationLaw period D.law h).map (reverseTorusLiftedPath period)) ≤
      ENNReal.ofReal (D.energy * (h : ℝ)) :=
  nativeStationarySignedWeakTorusWindow_klDiv D.probability D.reverseProbability D.trajectory
    D.trajectoryMeasurable D.stationary D.coefficients hh (D.forward h hh) (D.reversed h hh)
    (D.forwardBinding h hh) (D.reverseLaw h hh)

/-- Exact finite-mobility membership in the original Exp(1) lower epigraph
for a supplied stationary trajectory with signed weak representations.
Both native duration bounds are derived from those representations. -/
theorem epigraph :
    ((1 - D.clockCorrelation 1) / D.mobility, (1 - D.clockCorrelation 2) / D.mobility,
        D.energy / D.mobility) ∈
      frontierEpigraph := by
  obtain ⟨C, hC, hCb⟩ := D.coefficients.row_bound vis
  obtain ⟨B, hB, hBb⟩ := D.coefficients.drift_bound vis
  exact
    torusStationaryPath_epigraph_of_windowKL_and_moment period vis (D.probability : Measure Ω)
      D.trajectory D.stationary D.markov D.mobility B D.mobility_pos
      (fun h hh =>
        nativeStationarySignedWeakTorusWindow_moment D.probability D.trajectory
          D.trajectoryMeasurable D.stationary D.coefficients vis C hC hCb B hB hBb
          (D.forward h hh) (D.forwardBinding h hh))
      D.energy (D.coefficients.meanEnergy_nonneg D.stationaryLaw) D.windowKL

end NativeStationarySignedWeakTorus

/-- The Appendix B lower bound on the normalized cost liminf in the supplied
signed weak-model domain, using the actual clock correlations and mobility. -/
theorem nativeStationarySignedWeakTorus_lowerFrontier_le_liminf {J : Type*} {f : Filter J}
    [NeBot f] [f.IsCountablyGenerated]
    (D : J → NativeStationarySignedWeakTorus Ω Ξ ι period vis) {r : ℝ}
    (hm : Tendsto (fun j => (D j).mobility) f (𝓝 0))
    (hC₁ : ∀ᶠ j in f, (D j).clockCorrelation 1 = (1 + (D j).mobility)⁻¹)
    (hC₂ : Tendsto (fun j => (1 - (D j).clockCorrelation 2) / (D j).mobility) f (𝓝 r)) :
    lowerFrontier r ≤ liminf (fun j => ENNReal.ofReal ((D j).energy / (D j).mobility)) f :=
  lowerFrontier_le_liminf_normalized_cost hm
    (Eventually.of_forall fun j => (D j).mobility_pos) hC₁ hC₂
    (Eventually.of_forall fun j => (D j).epigraph)

end C201.AppendixB
