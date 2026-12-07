/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Siegel.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_siegel :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ (c : ℝ),
          0 < c ∧
            ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
              χ ≠ 1 →
                χ ^ 2 = 1 →
                  c * HPow.hPow (α := ℝ) (↑N : ℝ) (-ε) ≤ ‖DirichletCharacter.LFunction χ 1‖ :=
  _root_.SiegelThmLib.siegel
