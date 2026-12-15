/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RlTheoryInLean.Data.Matrix.Stochastic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_stationary_distribution_exists.{u} :
    ∀ {S : Type u} [Fintype S] [Nonempty S] (P : Matrix S S ℝ)
      [StochasticMatrix.RowStochastic P],
      ∃ (μ : S → ℝ), StochasticMatrix.StochasticVec μ ∧ StochasticMatrix.Stationary μ P :=
  _root_.StochasticMatrix.stationary_distribution_exists
