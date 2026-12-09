/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TernaryGoldbach.MainTheorems
meta import LeanPoolLinters.Challenge

/-! # Ternary Goldbach above the analytic cutoff -/

challenge_pair

public theorem problem_ternary_goldbach_large_of_hypotheses :
    ∀ _ : TernaryGoldbach.PlattGRH, TernaryGoldbach.TernaryGoldbachFrom (10 ^ 27) :=
  _root_.TernaryGoldbach.ternary_goldbach_large_of_hypotheses
