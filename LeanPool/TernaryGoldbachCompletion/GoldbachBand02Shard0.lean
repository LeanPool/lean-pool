/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard0.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard0.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand02

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard0 : Covered 15502926850 16039797762 :=
  SmallGoldbach.join (shard0Part0) (shard0Part1)

end SmallGoldbach.GoldbachBand02
