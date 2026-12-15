/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand06Shard56.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand06Shard56.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand06

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard56 : Covered 97644176386 98181047298 :=
  SmallGoldbach.join (shard56Part0) (shard56Part1)

end SmallGoldbach.GoldbachBand06
