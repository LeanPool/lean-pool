/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SumsThreeSquares.SumThreeSquares
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_blueprint_case_mod8_eq3 :
    ∀ (m : ℕ),
      Squarefree m → 0 < m → m % 8 = 3 → LeanPool.SumsThreeSquares.IsSumOfThreeSquares m :=
  _root_.LeanPool.SumsThreeSquares.blueprint_case_mod8_eq3
