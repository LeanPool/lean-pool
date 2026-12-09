/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LongTails.Theorems.GeneralizedSelfNormalizedConvex
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_result :
    LongTails.OracleTemplate.Convergence LongTails.Setups.GeneralizedSmoothAndConvex.spec
      LongTails.OracleTemplate.GeneralizedAccelerated.SelfNormalized.budget :=
  _root_.LongTails.OracleTemplate.GeneralizedAccelerated.SelfNormalized.result
