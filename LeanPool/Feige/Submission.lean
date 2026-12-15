/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Feige.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sharp_unit_slack_feige_complete :
    ∀ {n : ℕ}, 0 < n → Feige.IsOptimalFixedDimensionalFeigeBound n (Feige.sharpConstant n) :=
  _root_.Feige.sharp_unit_slack_feige_complete
