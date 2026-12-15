/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand03Shard5.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand03Shard5.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand03

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard5 : Covered 24629732354 25166603266 :=
  SmallGoldbach.join (shard5Part0) (shard5Part1)

end SmallGoldbach.GoldbachBand03
