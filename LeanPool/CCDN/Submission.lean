/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CCDN.ProjectiveDimensionGrowth
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_projective_dimension_growth :
    ∀ (n : ℕ), CCDN.ProjectiveGrowth n (CCDN.projectiveGrowthExponent n) :=
  _root_.CCDN.projective_dimension_growth
