/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EulerMascheroniBounds
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_eulerMascheroniConstant_le_upper :
    ∀ {n : ℕ}, 4 ≤ n →
      Real.eulerMascheroniConstant ≤
        (harmonic n : ℝ) - Real.log n - 1 / (2 * n) + 1 / (12 * n ^ 2) :=
  _root_.LeanPool.EulerMascheroniBounds.eulerMascheroniConstant_le_upper

public theorem problem_lower_le_eulerMascheroniConstant :
    ∀ {n : ℕ}, 4 ≤ n →
      (harmonic n : ℝ) - Real.log n - 1 / (2 * n) + 1 / (12 * n ^ 2) - 1 / (120 * n ^ 4) ≤
        Real.eulerMascheroniConstant :=
  _root_.LeanPool.EulerMascheroniBounds.lower_le_eulerMascheroniConstant
