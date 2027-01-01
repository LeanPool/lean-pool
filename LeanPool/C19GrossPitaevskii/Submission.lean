/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19GrossPitaevskii
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanDirac C19Jeans C19Bogoliubov C19GrossPitaevskii Filter
open scoped Topology

/-- The exact occupied carrier has a density derivative computed from its bare well balance
and measured phase. -/
public theorem problem_density_frequency_derivative :
    ∀ {b : ℝ}, Background b →
      HasDerivAt densityFrequency (orbitCoupling b) (occupation b) :=
  C19GrossPitaevskii.density_frequency_derivative

/-- The density coupling, which is the local derivative of the carrier frequency,
has a nonzero derivative at the restoring threshold. -/
public theorem problem_density_frequency_curvature :
    HasDerivAt densityCoupling thresholdFrequencyCurvature
      (occupation (criticalDensity 0)) :=
  C19GrossPitaevskii.density_frequency_curvature

/-- The density shift and phase gradient give exactly the native sound coefficient. -/
public theorem problem_sound_matches :
    soundSpeedSq = 2 * phaseGradient * scaledCoupling * thresholdOccupation :=
  C19GrossPitaevskii.sound_matches

/-- For each fixed positive resolved axis wave number, sufficiently refined live lattice modes
have squared frequencies exceeding the scalar cubic prediction. -/
public theorem problem_live_grid_eventually_above_cubic :
    ∀ {ξ : ℝ}, 0 < ξ →
      ∀ᶠ n in atTop, scalarPrediction ξ < slowFrequency ξ n ^ 2 ∧
        ∃ u, LiveSound (periodicC19Geometry (n + 3)) (axisRipple (n + 3) 1) 0
          (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u :=
  C19GrossPitaevskii.live_grid_eventually_above_cubic

/-- Keeping the distinct live amplitude and phase gradients yields the full limiting curve. -/
public theorem problem_two_gradient_recovers_native :
    ∀ ξ : ℝ, twoGradientDispersion ξ = bogoliubovFrequencySq ξ :=
  C19GrossPitaevskii.two_gradient_recovers_native
