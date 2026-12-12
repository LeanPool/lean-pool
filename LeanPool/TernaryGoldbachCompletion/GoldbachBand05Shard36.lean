/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard36.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand05Shard36.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand05

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard36 : Covered 65431921666 65968792578 :=
  SmallGoldbach.join (shard36Part0) (shard36Part1)

end SmallGoldbach.GoldbachBand05
