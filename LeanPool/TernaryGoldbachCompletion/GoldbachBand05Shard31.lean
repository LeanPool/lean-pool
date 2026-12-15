/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard31.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard31.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand05

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard31 : Covered 62747567106 63284438018 :=
  SmallGoldbach.join (shard31Part0) (shard31Part1)

end SmallGoldbach.GoldbachBand05
