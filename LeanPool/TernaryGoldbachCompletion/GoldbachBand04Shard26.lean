/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard26.Part00
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard26.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand04

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem shard26 : Covered 45567697922 46104568834 :=
  SmallGoldbach.join (shard26Part0) (shard26Part1)

end SmallGoldbach.GoldbachBand04
