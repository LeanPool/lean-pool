/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanDirac Complex C19Core.CoarseGraining C19Jeans C19Bogoliubov Filter Set
open scoped Topology

/-- One occupied preparation supports two live density-visible acoustic branches with disjoint
limiting phase-speed intervals. -/
public theorem problem_two_matter_sound_speeds :
    ∃ slow fast : ℝ,
      Real.sqrt (6*slow) ∈ Ioo (619/1000) (625/1000) ∧
      Real.sqrt (6*fast) ∈ Ioo (3862/1000) (3863/1000) ∧
      Tendsto (fun n => measuredFrequency (periodicSymbol n)
        (periodicRoot (64/1000) (65/1000) slow n)/pitch n) atTop (𝓝 (Real.sqrt (6*slow))) ∧
      Tendsto (fun n => measuredFrequency (periodicSymbol n)
        (periodicRoot (2486/1000) (2487/1000) fast n)/pitch n) atTop (𝓝 (Real.sqrt (6*fast))) ∧
      (∀ᶠ n in atTop, ∃ u v,
        LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0 seed (periodicSymbol n)
          (periodicRoot (64/1000) (65/1000) slow n) u ∧
        LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0 seed (periodicSymbol n)
          (periodicRoot (2486/1000) (2487/1000) fast n) v) :=
  C19Bogoliubov.two_matter_sound_speeds

/-- The homogeneous radial restoring determinant has a unique admissible zero. -/
public theorem problem_critical_density_unique :
    ∀ {b : ℝ}, Background b →
      (radialRest b = 0 ↔ b = criticalDensity 0) :=
  C19Bogoliubov.critical_density_unique

/-- The derived quadratic and quartic coefficients are both strictly positive. -/
public theorem problem_bogoliubov_coefficients_positive :
    0 < soundSpeedSq ∧ 0 < dispersionCoefficient :=
  C19Bogoliubov.bogoliubov_coefficients_positive

/-- For each fixed positive resolved axis wave number, exact live first variations in the joint
near-threshold scaling have principal-phase squared frequencies converging to the Bogoliubov
curve. -/
public theorem problem_bogoliubov_live_limit :
    ∀ (ξ : ℝ), 0 < ξ →
      (∀ n, pitch n = ξ*Real.sqrt (resolution ξ n)) ∧
      (∀ᶠ n in atTop, ∃ u, LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
          (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u) ∧
      (∀ᶠ n in atTop, Real.cos (timeStep*(resolution ξ n*slowFrequency ξ n)) =
          (tone (periodicSymbol n) (waveSlope ξ n)).re ∧
        timeStep*(resolution ξ n*slowFrequency ξ n) ∈ Ioo 0 Real.pi) ∧
      Tendsto (fun n => (slowFrequency ξ n)^2) atTop (𝓝 (bogoliubovFrequencySq ξ)) :=
  C19Bogoliubov.bogoliubov_live_limit
