/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos346.LimitExistsVariant
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_intended_problem_if_limit_exists :
    ∀ {a : ℕ → ℕ},
      StrictMono a →
        (∀ (n : ℕ), 0 < a n) →
          Erdos346.HasUniformRatioGap a →
            Erdos346.FiniteDeletionComplete a →
              Erdos346.InfiniteDeletionIncomplete a →
                (∃ L, 1 < L ∧ Filter.Tendsto (Erdos346.quotient a) Filter.atTop (nhds L)) →
                  Filter.Tendsto (Erdos346.quotient a) Filter.atTop (nhds Real.goldenRatio) :=
  _root_.Erdos346.intended_problem_if_limit_exists
