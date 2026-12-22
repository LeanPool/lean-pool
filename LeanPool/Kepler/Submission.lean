/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Kepler.Spec
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements for the Kepler conjecture -/

challenge_pair

public theorem problem_the_kepler_conjecture_e2e :
    ∀ V : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ u ∈ V, ∀ v ∈ V, dist u v < 2 → u = v) →
      ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
        ((V ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r).ncard : ℝ) ≤
          Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2 :=
  Kepler.Spec.the_kepler_conjecture_e2e

public theorem problem_spherePackingConstant_three_eq :
    SpherePackingBridge.SpherePackingConstant 3 =
      ENNReal.ofReal (Real.pi / Real.sqrt 18) :=
  Kepler.Spec.spherePackingConstant_three_eq

public theorem problem_leanEval_delta_three_eq :
    LeanEvalBridge.Δ 3 = Real.pi / Real.sqrt 18 :=
  Kepler.Spec.leanEval_delta_three_eq
