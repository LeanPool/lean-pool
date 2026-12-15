/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand01Shard0.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand01Shard0.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand01

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard0 : Covered 11207959554 11744830466 :=
  SmallGoldbach.join (shard0Part0) (shard0Part1)

end SmallGoldbach.GoldbachBand01
