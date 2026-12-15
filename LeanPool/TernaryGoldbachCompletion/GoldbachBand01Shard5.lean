/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand01Shard5.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand01Shard5.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand01

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard5 : Covered 13892314114 14429185026 :=
  SmallGoldbach.join (shard5Part0) (shard5Part1)

end SmallGoldbach.GoldbachBand01
