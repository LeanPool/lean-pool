/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ThreeGap.LinftyThreeTorusNine
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_nine_attained :
    ∃ (α : Fin 3 → ℝ),
      (∃ (k : Fin 3), Irrational (α k)) ∧
        ∃ (N : ℕ),
          2 ≤ N ∧
            9 ≤ (Finset.image (ThreeGap.DeltaCost.nnDist α N) (Finset.range (N + 1))).card :=
  _root_.ThreeGap.LinftyRecords3.nine_attained
