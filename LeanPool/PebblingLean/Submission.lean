/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PebblingLean.Paper
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_optimalPebblingNumber_theta :
    ∃ (C : ℝ),
      0 < C ∧
        ∀ (n : ℕ),
          (4 / 3) ^ n ≤ (↑(PebblingLean.Hypercube.Paper.optimalPebblingNumber n) : ℝ) ∧
            (↑(PebblingLean.Hypercube.Paper.optimalPebblingNumber n) : ℝ) ≤ C * (4 / 3) ^ n :=
  _root_.PebblingLean.Hypercube.Paper.optimalPebblingNumber_theta
