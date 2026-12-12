/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LeanComplexAnalysis.Harmonic.Positive.HarnackIneq
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_harnack_ineq :
    ∀ (u : ℂ → ℝ),
      (∀ z ∈ Metric.ball 0 1, 0 < u z) →
        InnerProductSpace.HarmonicOnNhd u (Metric.ball 0 1) →
          ∀ z ∈ Metric.ball 0 1,
            (1 - ‖z‖) / (1 + ‖z‖) * u 0 ≤ u z ∧ u z ≤ u 0 * (1 + ‖z‖) / (1 - ‖z‖) :=
  _root_.LeanPool.LeanComplexAnalysis.harnack_ineq
