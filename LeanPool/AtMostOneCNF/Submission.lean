/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.AtMostOneCNF.LowerBound
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

/-- The asymptotic clause lower bound for 2-CNF AtMostOne encodings. -/
public theorem at_most_one_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (m : ℕ) (φ : KPS2603.Formula n m), KPS2603.IsTwoCNF φ → KPS2603.EncodesAMO φ →
        2 * (n : ℝ) + (4 - ε) * Real.sqrt (n : ℝ) ≤ (φ.card : ℝ) :=
  KPS2603.atMostOne_lower_bound
