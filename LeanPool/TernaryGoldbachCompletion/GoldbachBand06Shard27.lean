/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand06Shard27.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand06Shard27.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand06

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard27 : Covered 82074919938 82611790850 :=
  SmallGoldbach.join (shard27Part0) (shard27Part1)

end SmallGoldbach.GoldbachBand06
