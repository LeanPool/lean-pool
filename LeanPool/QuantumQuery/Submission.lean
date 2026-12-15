/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.QuantumQuery.QueryBounds
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_boundedErrorQQuery_characterized_by_advPM :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      1 / 36 * QuantumQueryComplexity.advPM f ≤
          (↑(QuantumQueryComplexity.boundedErrorQQuery f) : ℝ) ∧
        (↑(QuantumQueryComplexity.boundedErrorQQuery f) : ℝ) ≤
          2 ^ 14 * QuantumQueryComplexity.advPM f :=
  _root_.QuantumQueryComplexity.boundedErrorQQuery_characterized_by_advPM
