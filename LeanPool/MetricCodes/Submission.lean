/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MetricCodes.Conclusion
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main_binary_theorem :
    ∀ {δ : ℝ},
      0 < δ →
        δ < 1 / 2 →
          MetricCodes.Hamming.binaryRate δ ≤ MetricCodes.Johnson.combinedVariationalRate δ ∧
            MetricCodes.Johnson.combinedVariationalRate δ < MetricCodes.Johnson.mrrwRate δ :=
  _root_.MetricCodes.Johnson.main_binary_theorem
