/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard21.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard21.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand05

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard21 : Covered 57378857986 57915728898 :=
  SmallGoldbach.join (shard21Part0) (shard21Part1)

end SmallGoldbach.GoldbachBand05
