/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard8.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard8.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand05

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard8 : Covered 50399536130 50936407042 :=
  SmallGoldbach.join (shard8Part0) (shard8Part1)

end SmallGoldbach.GoldbachBand05
