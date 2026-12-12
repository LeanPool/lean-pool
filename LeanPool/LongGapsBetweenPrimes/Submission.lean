/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LongGapsBetweenPrimes.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_long_prime_gaps :
    ∃ (c : ℝ) (X₀ : ℝ),
      0 < c ∧
        ∀ (X : ℝ),
          X₀ ≤ X →
            ∃ (n : ℕ),
              (↑(Nat.nth Nat.Prime (n + 1)) : ℝ) < X ∧
                c *
                    (Real.log X * Real.log (Real.log X) ^ 2 *
                        Real.log (Real.log (Real.log (Real.log X))) /
                      Real.log (Real.log (Real.log X)) ^ 2) <
                  HSub.hSub (α := ℝ) (↑(Nat.nth Nat.Prime (n + 1)) : ℝ)
                    (↑(Nat.nth Nat.Prime n) : ℝ) :=
  _root_.LongGapsBetweenPrimes.long_prime_gaps
