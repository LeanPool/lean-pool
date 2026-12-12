/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard18.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard18.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand04

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard18 : Covered 41272730626 41809601538 :=
  SmallGoldbach.join (shard18Part0) (shard18Part1)

end SmallGoldbach.GoldbachBand04
