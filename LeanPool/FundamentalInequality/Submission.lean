/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FundamentalInequality
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_fundamentalInequality.{u_1, u_2, u_3, u_4} :
    ∀ {K : Type u_1} [Field K] {ΓK : Type u_2} [LinearOrderedCommGroupWithZero ΓK]
      (vK : Valuation K ΓK) {L : Type u_3} [Field L] {ΓL : Type u_4}
      [LinearOrderedCommGroupWithZero ΓL] (vL : Valuation L ΓL) [Algebra K L]
      [vK.HasExtension vL] [FiniteDimensional K L],
      Valuation.ramificationIndex K vL * vK.residueDegree vL ≤ Module.finrank K L :=
  _root_.Valuation.fundamentalInequality
