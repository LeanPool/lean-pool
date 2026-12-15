/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand03Shard10.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand03Shard10.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand03

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard10 : Covered 27314086914 27850957826 :=
  SmallGoldbach.join (shard10Part0) (shard10Part1)

end SmallGoldbach.GoldbachBand03
