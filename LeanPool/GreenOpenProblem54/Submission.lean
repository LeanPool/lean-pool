/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GreenOpenProblem54.Proof
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_green_54_proved :
    ∀ (K : Set (ℕ → ℝ)),
      IsCompact K →
        Balanced ℝ K →
          0.99 ≤ (Green54.gaussianMeasureInf : Set (ℕ → ℝ) → ENNReal) K →
            ∃ (C : Set (ℕ → ℝ)),
              IsCompact C ∧
                Convex ℝ C ∧
                  C ⊆ HSMul.hSMul (self := @instHSMul _ _ Set.NSMul) 10 K ∧
                    1e-2 ≤ (Green54.gaussianMeasureInf : Set (ℕ → ℝ) → ENNReal) C :=
  _root_.GreenOpenProblem54.green_54_proved
