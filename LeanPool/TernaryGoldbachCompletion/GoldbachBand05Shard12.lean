/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard12.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard12.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand05

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard12 : Covered 52547019778 53083890690 :=
  SmallGoldbach.join (shard12Part0) (shard12Part1)

end SmallGoldbach.GoldbachBand05
