/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DeadEnds.InclusionExclusion
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_baseBDeadEnd_density_formula :
    ∀ (b : ℕ) (hb : 2 ≤ b),
      LeanPool.DeadEnds.baseBDeadEndDensity b hb =
        LeanPool.DeadEnds.explicitDensityFormula b :=
  _root_.LeanPool.DeadEnds.baseBDeadEnd_density_formula
