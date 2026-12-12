/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Sensitivity.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sensitivity_ge_sqrt_degree :
    ∀ {n : ℕ} (f : LeanPoolSensitivity.BoolFun n),
      1 ≤ f.degree → √(↑f.degree : ℝ) ≤ (↑f.sensitivity : ℝ) :=
  _root_.LeanPoolSensitivity.sensitivity_ge_sqrt_degree
