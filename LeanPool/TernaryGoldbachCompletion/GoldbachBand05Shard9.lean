/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard9.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard9.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand05

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard9 : Covered 50936407042 51473277954 :=
  SmallGoldbach.join (shard9Part0) (shard9Part1)

end SmallGoldbach.GoldbachBand05
