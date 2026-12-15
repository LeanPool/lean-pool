/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand03Shard13.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand03Shard13.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand03

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard13 : Covered 28924699650 29461570562 :=
  SmallGoldbach.join (shard13Part0) (shard13Part1)

end SmallGoldbach.GoldbachBand03
