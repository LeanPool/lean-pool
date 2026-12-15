/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand01Shard6.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand01Shard6.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand01

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard6 : Covered 14429185026 14966055938 :=
  SmallGoldbach.join (shard6Part0) (shard6Part1)

end SmallGoldbach.GoldbachBand01
