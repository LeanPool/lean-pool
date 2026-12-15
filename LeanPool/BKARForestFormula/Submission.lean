/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BKARForestFormula.BKAR.Formula
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_bkar_formula_forestIndex_cube_contributions.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (ρ : (BKAR.Edge V → ℝ) → ℝ),
      BKAR.BKARContDiff ρ → ρ BKAR.oneConfig = ∑ I : BKAR.ForestIndex V, I.cubeContribution ρ :=
  _root_.BKAR.bkar_formula_forestIndex_cube_contributions
