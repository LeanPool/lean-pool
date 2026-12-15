/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange140728067074Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange140728067074Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange140728067074

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 140728067074 141264937986 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange140728067074
