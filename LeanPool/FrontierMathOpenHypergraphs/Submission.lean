/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FrontierMathOpenHypergraphs.Uniform
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_thm_main_H_lower_bound :
    ∀ (n : ℕ), 15 ≤ n → 25 * HypergraphLowerBound.H n ≥ 26 * HypergraphLowerBound.k n :=
  _root_.HypergraphLowerBound.thm_main_H_lower_bound
