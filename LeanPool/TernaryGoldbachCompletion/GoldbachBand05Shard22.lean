/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard22.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard22.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand05

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard22 : Covered 57915728898 58452599810 :=
  SmallGoldbach.join (shard22Part0) (shard22Part1)

end SmallGoldbach.GoldbachBand05
