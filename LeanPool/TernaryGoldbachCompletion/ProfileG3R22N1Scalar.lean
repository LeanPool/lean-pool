/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.DirectSound
public import LeanPool.TernaryGoldbachCompletion.ProfileG3R22N1Entries
public import LeanPool.TernaryGoldbachCompletion.ProfileTape16positiveFormula

/-! # ProfileG3R22N1Scalar

Part of the certified ternary Goldbach development. -/

@[expose] public section

open ScaledGrid GoldbachEnergy
namespace ProfileG3R22N1
theorem scalar22 : (profilePriceExpr 16 false).real (fun i => val (v22 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked22 656 (by decide +kernel) _ ProfileTape16positive.formula cap22
theorem row22 : profilePrice (val (v22 0)) (val (v22 1)) (val (v22 2)) (val (v22 3)) 48189030400
  16 (val (v22 5)) (val (v22 6)) (val (v22 7)) (val (v22 8)) ≤ 0.315 := by
  have h := scalar22
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v22, args22, val, scale]
end ProfileG3R22N1
