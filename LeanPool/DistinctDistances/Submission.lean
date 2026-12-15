/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DistinctDistances.S4ConstantGain
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_numDistances_gt_one_third_add_kappa_image_gap :
    ∀ {n : ℕ} {p : Esgk.Config n},
      Function.Injective p →
        EuclideanGeometry.InGeneralPosition p.toFinset →
          10000 ≤ n → (1 / 3 + 1 / 40) * (↑n : ℝ) < (↑(Esgk.NumDistances p) : ℝ) :=
  _root_.Esgk.numDistances_gt_one_third_add_kappa_image_gap
