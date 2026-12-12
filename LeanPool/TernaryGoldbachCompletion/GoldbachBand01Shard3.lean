/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand01Shard3.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand01Shard3.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand01

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard3 : Covered 12818572290 13355443202 :=
  SmallGoldbach.join (shard3Part0) (shard3Part1)

end SmallGoldbach.GoldbachBand01
