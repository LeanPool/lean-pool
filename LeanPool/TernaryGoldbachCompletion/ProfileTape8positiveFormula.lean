/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProfileTape8positive
public import LeanPool.TernaryGoldbachCompletion.ScaledBinding
public import LeanPool.TernaryGoldbachCompletion.ProfileFormula

/-! # ProfileTape8positiveFormula

Part of the certified ternary Goldbach development. -/

@[expose] public section

open ScaledGrid GoldbachEnergy
namespace ProfileTape8positive
theorem formula : expression tape.fetch 410 = profilePriceExpr 8 false := by decide +kernel
end ProfileTape8positive
