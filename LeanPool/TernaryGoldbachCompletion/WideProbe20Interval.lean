/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.WideProbe20Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.WideProbe20Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.WideProbe20Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.WideProbe20Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.WideProbe20Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.WideProbe20Interval.Part05
public import LeanPool.TernaryGoldbachCompletion.WideProbe20Interval.Part06
public import LeanPool.TernaryGoldbachCompletion.WideProbe20Interval.Part07

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.WideProbe20

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 267429602306 267966473218 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (coveredPart0) (coveredPart1))
    (SmallGoldbach.join (coveredPart2) (coveredPart3))) (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart4) (coveredPart5)) (SmallGoldbach.join (coveredPart6)
    (coveredPart7)))

end SmallGoldbach.WideProbe20
