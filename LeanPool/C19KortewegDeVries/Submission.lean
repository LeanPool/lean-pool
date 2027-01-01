/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open C19Jeans C19Bogoliubov C19KdV C19KdV.Packet C19Core.CoarseGraining LeanDirac Filter
open scoped Topology

/-- The moving-profile phase defect yields the stationary ray curvature. -/
public theorem problem_native_projected_steepening :
    ∀ s : ℝ, HasDerivAt (fun l =>
      deriv (projectedImbalance (matterProfile s) (regulatorProfile s) s l) 0)
      (currentCurvature s) 0 :=
  C19KdV.Packet.native_projected_steepening

/-- The projected steepening term is nonzero throughout the slow interval. -/
public theorem problem_native_slow_steepening_nonzero :
    ∀ {s : ℝ}, s ∈ slowBand →
      0 < deriv (fun l =>
        deriv (projectedImbalance (matterProfile s) (regulatorProfile s) s l) 0) 0 :=
  C19KdV.Packet.native_slow_steepening_nonzero

/-- The exact centered tangent energy controls the increment all along the axis band. -/
public theorem problem_axis_tangent_energy_coercive :
    ∀ {k : ℝ}, k ∈ Set.Icc 0 24 → ∀ u v : Components ℝ,
      modeNormSq (difference v u) / 40 +
        timeStep^2 * modeStiffness k (midpoint u v) (midpoint u v) ≤ modeEnergy k u v :=
  C19KdV.Packet.axis_tangent_energy_coercive

/-- The limiting reference harmonic time derivative equals the native rescaling of the independently
linearized Lax commutator. -/
public theorem problem_native_cubic_time_matches_linearized_lax :
    ∀ s τ x : ℝ, HasDerivAt (fun t => slowReferenceHarmonic s t x)
      ((-cubicFrequency s) * deriv (fun ε => laxHarmonicCommutator s τ ε x) 0) τ :=
  C19KdV.native_cubic_time_matches_linearized_lax

/-- An actual nonzero live slow branch has negative cubic coefficient and a nonzero independent Lax
linearization at quadrature. -/
public theorem problem_native_slow_linearized_lax_witness :
    ∃ s : ℝ, IsolatedSlope (64 / 1000) (65 / 1000) s ∧ cubicFrequency s < 0 ∧
      deriv (fun ε => laxHarmonicCommutator s 0 ε (Real.pi / 2)) 0 = -1 ∧
      HasDerivAt (fun t => slowReferenceHarmonic s t (Real.pi / 2)) (cubicFrequency s) 0 ∧
      ∀ᶠ n in atTop, ∃ u,
        LiveSound (periodicC19Geometry (n + 3)) (axisRipple (n + 3) 1) 0 seed (periodicSymbol n)
          (periodicRoot (64 / 1000) (65 / 1000) s n) u :=
  C19KdV.native_slow_linearized_lax_witness
