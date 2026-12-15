/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProfileTape1touching
public import LeanPool.TernaryGoldbachCompletion.ScaledBinding
public import LeanPool.TernaryGoldbachCompletion.ProfileFormula

/-! # ProfileTape1touchingFormula

Part of the certified ternary Goldbach development. -/

@[expose] public section

open ScaledGrid GoldbachEnergy
namespace ProfileTape1touching
theorem formula : expression tape.fetch 178 = profilePriceExpr 1 true := by decide +kernel
end ProfileTape1touching
