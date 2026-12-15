/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.DirectSound
public import LeanPool.TernaryGoldbachCompletion.ProfileG1R12N1Entries
public import LeanPool.TernaryGoldbachCompletion.ProfileTape2positiveFormula

/-! # ProfileG1R12N1Scalar

Part of the certified ternary Goldbach development. -/

@[expose] public section

open ScaledGrid GoldbachEnergy
namespace ProfileG1R12N1
theorem scalar12 : (profilePriceExpr 2 false).real (fun i => val (v12 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked12 224 (by decide +kernel) _ ProfileTape2positive.formula cap12
theorem row12 : profilePrice (val (v12 0)) (val (v12 1)) (val (v12 2)) (val (v12 3)) 4047962620 2
  (val (v12 5)) (val (v12 6)) (val (v12 7)) (val (v12 8)) ≤ 0.315 := by
  have h := scalar12
  rw [profilePriceExpr_real _ 2 4047962620 _] at h
  · exact h
  all_goals norm_num [v12, args12, val, scale]
end ProfileG1R12N1
