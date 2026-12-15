/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LatticeTriangle.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_analyticEngine_lower_bound :
    ∀ (η θ : ℝ),
      0 < η →
        η < 1 / 6 →
          0 < θ →
            θ < 1 →
              ∀ (ε : ℝ),
                0 < ε →
                  ∃ (N₀ : ℕ),
                    ∀ (n : ℕ),
                      N₀ ≤ n →
                        (↑(largestPrimeFactor n) : ℝ) ≥ HPow.hPow (α := ℝ) (↑n : ℝ) θ →
                          HDiv.hDiv (α := ℝ) (↑(badPairsSet n η).ncard : ℝ)
                              (↑(truncatedObtuseRegion n η).ncard : ℝ) <
                            ε :=
  _root_.analyticEngine_lower_bound
