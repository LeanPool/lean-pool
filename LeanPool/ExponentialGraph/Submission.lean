/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.MetricApproximation
meta import LeanPoolLinters.Challenge

/-! # A metric conjecture of Waldschmidt on the exponential graph -/

challenge_pair

open ExponentialGraph

open MeasureTheory

public theorem metric_approximation : ∀ n : ℕ, 0 < n →
    ∃ c : ℝ, 0 < c ∧
      (∀ᵐ x : Fin n → ℝ ∂volume, ∃ M₀ : ℕ, 1 ≤ M₀ ∧
        ∀ (γ : AlgebraicTuple n) (μ : ℝ),
          max (M₀ : ℝ) (max (tupleDegree γ : ℝ) ((tupleDegree γ : ℝ) * maxHeight γ)) ≤ μ →
          Real.exp (-c * (tupleDegree γ : ℝ) ^ (1 / (2 * (n : ℝ))) * μ) ≤
            graphError (fun i ↦ (x i : ℂ)) γ) ∧
      (∀ᵐ x : Fin n → ℂ ∂volume, ∃ M₀ : ℕ, 1 ≤ M₀ ∧
        ∀ (γ : AlgebraicTuple n) (μ : ℝ),
          max (M₀ : ℝ) (max (tupleDegree γ : ℝ) ((tupleDegree γ : ℝ) * maxHeight γ)) ≤ μ →
          Real.exp (-c * (tupleDegree γ : ℝ) ^ (1 / (2 * (n : ℝ))) * μ) ≤ graphError x γ) :=
  ExponentialGraph.metric_simultaneous_approximation
