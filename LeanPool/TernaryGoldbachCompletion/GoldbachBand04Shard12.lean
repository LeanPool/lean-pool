/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard12.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard12.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand04

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard12 : Covered 38051505154 38588376066 :=
  SmallGoldbach.join (shard12Part0) (shard12Part1)

end SmallGoldbach.GoldbachBand04
