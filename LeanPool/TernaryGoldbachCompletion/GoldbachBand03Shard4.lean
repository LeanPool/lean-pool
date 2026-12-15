/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand03Shard4.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand03Shard4.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand03

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard4 : Covered 24092861442 24629732354 :=
  SmallGoldbach.join (shard4Part0) (shard4Part1)

end SmallGoldbach.GoldbachBand03
