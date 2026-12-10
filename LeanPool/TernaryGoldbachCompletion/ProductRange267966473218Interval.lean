/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange267966473218Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange267966473218Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange267966473218

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 267966473218 268503344130 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange267966473218
