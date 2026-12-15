/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProfileG1R0N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG1R12N1Interval
public import LeanPool.TernaryGoldbachCompletion.ProfileG1R13N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG1R25N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG1R37N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG1R49N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG1R61N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG1R73N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG1R85N12Batch
public import LeanPool.TernaryGoldbachCompletion.ProfileG1R97N5Batch

/-! # ProfileGroup1

Part of the certified ternary Goldbach development. -/

@[expose] public section

open GoldbachEnergy.Profile
namespace ProfileGroup1
theorem rows : PriceRows 44.44 46.052 30 100000000 4047962620 pieces1 := Between.all (n := 102) (by
  decide +kernel) (Between.join (Between.join (Between.join ProfileG1R0N12.interval
  ProfileG1R12N1.interval) (Between.join ProfileG1R13N12.interval (Between.join
  ProfileG1R25N12.interval ProfileG1R37N12.interval))) (Between.join (Between.join
  ProfileG1R49N12.interval ProfileG1R61N12.interval) (Between.join ProfileG1R73N12.interval
  (Between.join ProfileG1R85N12.interval ProfileG1R97N5.interval))))
end ProfileGroup1
