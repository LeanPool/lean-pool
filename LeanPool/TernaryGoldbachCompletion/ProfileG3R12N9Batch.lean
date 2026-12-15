/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.DirectSound
public import LeanPool.TernaryGoldbachCompletion.ProfileG3R12N9Entries
public import LeanPool.TernaryGoldbachCompletion.ProfileTape16positiveFormula
public import LeanPool.TernaryGoldbachCompletion.ProfileNumbers

/-! # ProfileG3R12N9Batch

Part of the certified ternary Goldbach development. -/

@[expose] public section

open ScaledGrid GoldbachEnergy
namespace ProfileG3R12N9
theorem scalar12 : (profilePriceExpr 16 false).real (fun i => val (v12 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked12 656 (by decide +kernel) _ ProfileTape16positive.formula cap12
theorem row12 : profilePrice (val (v12 0)) (val (v12 1)) (val (v12 2)) (val (v12 3)) 48189030400
  16 (val (v12 5)) (val (v12 6)) (val (v12 7)) (val (v12 8)) ≤ 0.315 := by
  have h := scalar12
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v12, args12, val, scale]
theorem scalar13 : (profilePriceExpr 16 false).real (fun i => val (v13 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked13 656 (by decide +kernel) _ ProfileTape16positive.formula cap13
theorem row13 : profilePrice (val (v13 0)) (val (v13 1)) (val (v13 2)) (val (v13 3)) 48189030400
  16 (val (v13 5)) (val (v13 6)) (val (v13 7)) (val (v13 8)) ≤ 0.315 := by
  have h := scalar13
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v13, args13, val, scale]
theorem scalar14 : (profilePriceExpr 16 false).real (fun i => val (v14 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked14 656 (by decide +kernel) _ ProfileTape16positive.formula cap14
theorem row14 : profilePrice (val (v14 0)) (val (v14 1)) (val (v14 2)) (val (v14 3)) 48189030400
  16 (val (v14 5)) (val (v14 6)) (val (v14 7)) (val (v14 8)) ≤ 0.315 := by
  have h := scalar14
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v14, args14, val, scale]
theorem scalar15 : (profilePriceExpr 16 false).real (fun i => val (v15 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked15 656 (by decide +kernel) _ ProfileTape16positive.formula cap15
theorem row15 : profilePrice (val (v15 0)) (val (v15 1)) (val (v15 2)) (val (v15 3)) 48189030400
  16 (val (v15 5)) (val (v15 6)) (val (v15 7)) (val (v15 8)) ≤ 0.315 := by
  have h := scalar15
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v15, args15, val, scale]
theorem scalar16 : (profilePriceExpr 16 false).real (fun i => val (v16 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked16 656 (by decide +kernel) _ ProfileTape16positive.formula cap16
theorem row16 : profilePrice (val (v16 0)) (val (v16 1)) (val (v16 2)) (val (v16 3)) 48189030400
  16 (val (v16 5)) (val (v16 6)) (val (v16 7)) (val (v16 8)) ≤ 0.315 := by
  have h := scalar16
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v16, args16, val, scale]
theorem scalar17 : (profilePriceExpr 16 false).real (fun i => val (v17 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked17 656 (by decide +kernel) _ ProfileTape16positive.formula cap17
theorem row17 : profilePrice (val (v17 0)) (val (v17 1)) (val (v17 2)) (val (v17 3)) 48189030400
  16 (val (v17 5)) (val (v17 6)) (val (v17 7)) (val (v17 8)) ≤ 0.315 := by
  have h := scalar17
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v17, args17, val, scale]
theorem scalar18 : (profilePriceExpr 16 false).real (fun i => val (v18 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked18 656 (by decide +kernel) _ ProfileTape16positive.formula cap18
theorem row18 : profilePrice (val (v18 0)) (val (v18 1)) (val (v18 2)) (val (v18 3)) 48189030400
  16 (val (v18 5)) (val (v18 6)) (val (v18 7)) (val (v18 8)) ≤ 0.315 := by
  have h := scalar18
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v18, args18, val, scale]
theorem scalar19 : (profilePriceExpr 16 false).real (fun i => val (v19 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked19 656 (by decide +kernel) _ ProfileTape16positive.formula cap19
theorem row19 : profilePrice (val (v19 0)) (val (v19 1)) (val (v19 2)) (val (v19 3)) 48189030400
  16 (val (v19 5)) (val (v19 6)) (val (v19 7)) (val (v19 8)) ≤ 0.315 := by
  have h := scalar19
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v19, args19, val, scale]
theorem scalar20 : (profilePriceExpr 16 false).real (fun i => val (v20 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked20 656 (by decide +kernel) _ ProfileTape16positive.formula cap20
theorem row20 : profilePrice (val (v20 0)) (val (v20 1)) (val (v20 2)) (val (v20 3)) 48189030400
  16 (val (v20 5)) (val (v20 6)) (val (v20 7)) (val (v20 8)) ≤ 0.315 := by
  have h := scalar20
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v20, args20, val, scale]
end ProfileG3R12N9
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG3R12N9
private theorem one12 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 12 13 := by
  apply Between.one
  have shape : pieces3[12]! = (⟨586170615, 615997836, 4, 7, 16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row12
  norm_num [Piece.Price, point, v12, args12, val, scale] at h ⊢
  exact h
private theorem one13 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 13 14 := by
  apply Between.one
  have shape : pieces3[13]! = (⟨615997836, 646007322, 4, 7, 16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row13
  norm_num [Piece.Price, point, v13, args13, val, scale] at h ⊢
  exact h
private theorem one14 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 14 15 := by
  apply Between.one
  have shape : pieces3[14]! = (⟨646007322, 676200188, 4, 7, 16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row14
  norm_num [Piece.Price, point, v14, args14, val, scale] at h ⊢
  exact h
private theorem one15 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 15 16 := by
  apply Between.one
  have shape : pieces3[15]! = (⟨676200188, 706577552, 4, 7, 16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row15
  norm_num [Piece.Price, point, v15, args15, val, scale] at h ⊢
  exact h
private theorem one16 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 16 17 := by
  apply Between.one
  have shape : pieces3[16]! = (⟨706577552, 737140545, 4, 7, 16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row16
  norm_num [Piece.Price, point, v16, args16, val, scale] at h ⊢
  exact h
private theorem one17 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 17 18 := by
  apply Between.one
  have shape : pieces3[17]! = (⟨737140545, 767890299, 4, 7, 16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row17
  norm_num [Piece.Price, point, v17, args17, val, scale] at h ⊢
  exact h
private theorem one18 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 18 19 := by
  apply Between.one
  have shape : pieces3[18]! = (⟨767890299, 798827956, 4, 7, 16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row18
  norm_num [Piece.Price, point, v18, args18, val, scale] at h ⊢
  exact h
private theorem one19 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 19 20 := by
  apply Between.one
  have shape : pieces3[19]! = (⟨798827956, 829954663, 4, 7, 16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row19
  norm_num [Piece.Price, point, v19, args19, val, scale] at h ⊢
  exact h
private theorem one20 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 20 21 := by
  apply Between.one
  have shape : pieces3[20]! = (⟨829954663, 861271578, 4, 7, 16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row20
  norm_num [Piece.Price, point, v20, args20, val, scale] at h ⊢
  exact h
theorem interval : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 12 21 :=
  (Between.join (Between.join (Between.join one12 one13) (Between.join one14 one15)) (Between.join
  (Between.join one16 one17) (Between.join one18 (Between.join one19 one20))))
end ProfileG3R12N9
