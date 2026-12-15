/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard25.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard25.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand04

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard25 : Covered 45030827010 45567697922 :=
  SmallGoldbach.join (shard25Part0) (shard25Part1)

end SmallGoldbach.GoldbachBand04
