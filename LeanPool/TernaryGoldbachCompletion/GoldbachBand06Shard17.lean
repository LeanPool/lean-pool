/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand06Shard17.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand06Shard17.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand06

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard17 : Covered 76706210818 77243081730 :=
  SmallGoldbach.join (shard17Part0) (shard17Part1)

end SmallGoldbach.GoldbachBand06
