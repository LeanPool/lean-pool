/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval

/-! The finite recursion for the right walk started one step before its first barrier
(MQR (2.19)). Landing on a barrier is allowed at a nonterminal step. -/

@[expose] public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

/-- The probability of first strictly crossing the barriers at the last listed barrier. -/
noncomputable def rightFirstHitAtLast : List ℤ → ℤ → ℝ
  | [], _ => 0
  | [b], z => (2 : ℝ) ^ min 0 (z - b)
  | b :: c :: bs, z =>
      ∑ w ∈ Finset.Ioc z b, qPower 1 w z * rightFirstHitAtLast (c :: bs) w

end KPZDirectedLandscape.TASEP
