/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProfileTape2touching
public import LeanPool.TernaryGoldbachCompletion.ScaledBinding
public import LeanPool.TernaryGoldbachCompletion.ProfileFormula

/-! # ProfileTape2touchingFormula

Part of the certified ternary Goldbach development. -/

@[expose] public section

open ScaledGrid GoldbachEnergy
namespace ProfileTape2touching
theorem formula : expression tape.fetch 215 = profilePriceExpr 2 true := by decide +kernel
end ProfileTape2touching
