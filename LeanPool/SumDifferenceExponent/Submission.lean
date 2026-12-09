/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SumDifferenceExponent.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sSup_admissibleExponents :
    SupSet.sSup SumDifferenceExponent.admissibleExponents = 2 :=
  _root_.SumDifferenceExponent.sSup_admissibleExponents
