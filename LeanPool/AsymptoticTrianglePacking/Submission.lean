/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AsymptoticTrianglePacking.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_trianglePackingGap :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ (n₀ : ℕ),
          ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
            [DecidableRel G.Adj],
            n₀ ≤ Fintype.card V →
              Nibble.YusterE.nu3star G - (↑(Nibble.YusterE.nu3 G) : ℝ) ≤
                ε * HPow.hPow (α := ℝ) (↑(Fintype.card V) : ℝ) 2 :=
  _root_.LeanPool.AsymptoticTrianglePacking.trianglePackingGap
