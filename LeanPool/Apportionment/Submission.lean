/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Apportionment.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_balinski_young :
    ∀ (rule : Apportionment.Rule) [Apportionment.IsAnonymous rule]
      [_h_quota : Apportionment.IsQuotaRule rule], ¬Apportionment.IsPopulationMonotone rule :=
  _root_.Apportionment.balinski_young
