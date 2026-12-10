/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProfileG0R0N4Interval
public import LeanPool.TernaryGoldbachCompletion.ProfileG0R4N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG0R16N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG0R28N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG0R40N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG0R52N4Batch

/-! # ProfileGroup0

Part of the certified ternary Goldbach development. -/

@[expose] public section

open GoldbachEnergy.Profile
namespace ProfileGroup0
theorem rows : PriceRows 44.44 46.052 30 1 100000000 pieces0 := Between.all (n := 56)
  (by decide +kernel) (Between.join (Between.join ProfileG0R0N4.interval (Between.join
  ProfileG0R4N12.interval
  ProfileG0R16N12.interval)) (Between.join ProfileG0R28N12.interval (Between.join
  ProfileG0R40N12.interval ProfileG0R52N4.interval)))
end ProfileGroup0
