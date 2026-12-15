/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard4.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard4.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand04

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard4 : Covered 33756537858 34293408770 :=
  SmallGoldbach.join (shard4Part0) (shard4Part1)

end SmallGoldbach.GoldbachBand04
