/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LeanBooleanfun.Arrow
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_dictator_of_condorcet_and_unanimous :
    ∀ {n : ℕ} {f : LeanPool.LeanBooleanfun.BooleanFun.BooleanFunc n}
      [_hbv : LeanPool.LeanBooleanfun.BooleanFun.BooleanValued f],
      LeanPool.LeanBooleanfun.BooleanFun.BV.IsUnanimous f →
        LeanPool.LeanBooleanfun.BooleanFun.BV.IsCondorcet f →
          LeanPool.LeanBooleanfun.BooleanFun.BV.HasDictator f :=
  _root_.LeanPool.LeanBooleanfun.BooleanFun.BV.dictator_of_condorcet_and_unanimous
