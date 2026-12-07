/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PoincareThreeBody.LocalEnergyLeaf
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_nonintegrability_of_collisionBand :
    ¬∃ (δ : ℝ),
        0 < δ ∧
          ∃ (F : ℝ → LeanPool.PoincareThreeBody.PhaseSpace → ℝ),
            LeanPool.PoincareThreeBody.IsJointlyAnalytic δ F ∧
              LeanPool.PoincareThreeBody.IsFirstIntegralFamily δ F ∧
                LeanPool.PoincareThreeBody.IsIndependentSomewhere δ F :=
  _root_.LeanPool.PoincareThreeBody.nonintegrability_of_collisionBand
