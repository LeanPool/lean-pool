/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MooreBound.DegreeDiameter.Results
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem_1_1 :
    ∀ {k : ℕ},
      0 < k →
        Filter.Tendsto
          (fun (d : ℕ) ↦
            (↑(MooreBound.DegreeDiameter.nKD k d) : ℝ) / HPow.hPow (α := ℝ) (↑d : ℝ) k)
          Filter.atTop (nhds 1) :=
  _root_.MooreBound.DegreeDiameter.theorem_1_1
