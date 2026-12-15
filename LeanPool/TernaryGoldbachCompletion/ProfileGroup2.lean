/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProfileG2R0N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG2R12N2Batch

/-! # ProfileGroup2

Part of the certified ternary Goldbach development. -/

@[expose] public section

open GoldbachEnergy.Profile
namespace ProfileGroup2
theorem rows : PriceRows 46.05 56 70 1 100000000 pieces2 := Between.all (n := 14)
  (by decide +kernel) (Between.join ProfileG2R0N12.interval ProfileG2R12N2.interval)
end ProfileGroup2
