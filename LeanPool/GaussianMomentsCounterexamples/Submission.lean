/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GaussianMomentsCounterexamples.Counterexamples
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_not_GMC_of_three_le :
    ∀ (n : ℕ), 3 ≤ n → ¬GaussianMomentsCounterexamples.GMC n :=
  _root_.GaussianMomentsCounterexamples.not_GMC_of_three_le
