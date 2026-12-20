/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.RouteScan338345
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.PackedCoordinates
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.Routes108
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block345Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions

public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.Routes000

/-! Check gluing witnesses and assemble the verified table for block 345. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block345.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345



open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 339) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 339) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluing (present := flagsPresent) (blockIndex 0, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 339 := @Nat.sub_lt_sub_right j.val 339 0 h j.isLt
  let k : Fin 339 := ⟨j.val - 0, hj⟩
  have he : 0 + (j.val - 0) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow000OK k
  unfold RouteRow000Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow000[j.val - 0]?.getD default)
    (blockIndex 0, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 0 (by decide)] using hk)
theorem RouteRow001Valid (j : Fin 339) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluing (present := flagsPresent) (blockIndex 1, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 338 := @Nat.sub_lt_sub_right j.val 339 1 h j.isLt
  let k : Fin 338 := ⟨j.val - 1, hj⟩
  have he : 1 + (j.val - 1) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow001OK k
  unfold RouteRow001Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow001[j.val - 1]?.getD default)
    (blockIndex 1, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 1 (by decide)] using hk)
theorem RouteRow002Valid (j : Fin 339) (h : 2 ≤ j.val) :
    let route := (RouteRow002[j.val - 2]?).getD default
    gluing (present := flagsPresent) (blockIndex 2, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 2 < 337 := @Nat.sub_lt_sub_right j.val 339 2 h j.isLt
  let k : Fin 337 := ⟨j.val - 2, hj⟩
  have he : 2 + (j.val - 2) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow002OK k
  unfold RouteRow002Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow002[j.val - 2]?.getD default)
    (blockIndex 2, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 2 (by decide)] using hk)
theorem RouteRow003Valid (j : Fin 339) (h : 3 ≤ j.val) :
    let route := (RouteRow003[j.val - 3]?).getD default
    gluing (present := flagsPresent) (blockIndex 3, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 3 < 336 := @Nat.sub_lt_sub_right j.val 339 3 h j.isLt
  let k : Fin 336 := ⟨j.val - 3, hj⟩
  have he : 3 + (j.val - 3) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow003OK k
  unfold RouteRow003Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow003[j.val - 3]?.getD default)
    (blockIndex 3, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 3 (by decide)] using hk)
theorem RouteRow004Valid (j : Fin 339) (h : 4 ≤ j.val) :
    let route := (RouteRow004[j.val - 4]?).getD default
    gluing (present := flagsPresent) (blockIndex 4, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 4 < 335 := @Nat.sub_lt_sub_right j.val 339 4 h j.isLt
  let k : Fin 335 := ⟨j.val - 4, hj⟩
  have he : 4 + (j.val - 4) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow004OK k
  unfold RouteRow004Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow004[j.val - 4]?.getD default)
    (blockIndex 4, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 4 (by decide)] using hk)
theorem RouteRow005Valid (j : Fin 339) (h : 5 ≤ j.val) :
    let route := (RouteRow005[j.val - 5]?).getD default
    gluing (present := flagsPresent) (blockIndex 5, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 5 < 334 := @Nat.sub_lt_sub_right j.val 339 5 h j.isLt
  let k : Fin 334 := ⟨j.val - 5, hj⟩
  have he : 5 + (j.val - 5) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow005OK k
  unfold RouteRow005Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow005[j.val - 5]?.getD default)
    (blockIndex 5, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 5 (by decide)] using hk)
theorem RouteRow006Valid (j : Fin 339) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluing (present := flagsPresent) (blockIndex 6, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 333 := @Nat.sub_lt_sub_right j.val 339 6 h j.isLt
  let k : Fin 333 := ⟨j.val - 6, hj⟩
  have he : 6 + (j.val - 6) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow006[j.val - 6]?.getD default)
    (blockIndex 6, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 6 (by decide)] using hk)
theorem RouteRow007Valid (j : Fin 339) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluing (present := flagsPresent) (blockIndex 7, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 332 := @Nat.sub_lt_sub_right j.val 339 7 h j.isLt
  let k : Fin 332 := ⟨j.val - 7, hj⟩
  have he : 7 + (j.val - 7) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow007[j.val - 7]?.getD default)
    (blockIndex 7, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 7 (by decide)] using hk)
theorem RouteRow008Valid (j : Fin 339) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluing (present := flagsPresent) (blockIndex 8, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 331 := @Nat.sub_lt_sub_right j.val 339 8 h j.isLt
  let k : Fin 331 := ⟨j.val - 8, hj⟩
  have he : 8 + (j.val - 8) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow008OK k
  unfold RouteRow008Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow008[j.val - 8]?.getD default)
    (blockIndex 8, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 8 (by decide)] using hk)
theorem RouteRow009Valid (j : Fin 339) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    gluing (present := flagsPresent) (blockIndex 9, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 9 < 330 := @Nat.sub_lt_sub_right j.val 339 9 h j.isLt
  let k : Fin 330 := ⟨j.val - 9, hj⟩
  have he : 9 + (j.val - 9) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow009OK k
  unfold RouteRow009Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow009[j.val - 9]?.getD default)
    (blockIndex 9, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 9 (by decide)] using hk)
theorem RouteRow010Valid (j : Fin 339) (h : 10 ≤ j.val) :
    let route := (RouteRow010[j.val - 10]?).getD default
    gluing (present := flagsPresent) (blockIndex 10, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 10 < 329 := @Nat.sub_lt_sub_right j.val 339 10 h j.isLt
  let k : Fin 329 := ⟨j.val - 10, hj⟩
  have he : 10 + (j.val - 10) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow010OK k
  unfold RouteRow010Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow010[j.val - 10]?.getD default)
    (blockIndex 10, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 10 (by decide)] using hk)
theorem RouteRow011Valid (j : Fin 339) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluing (present := flagsPresent) (blockIndex 11, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 328 := @Nat.sub_lt_sub_right j.val 339 11 h j.isLt
  let k : Fin 328 := ⟨j.val - 11, hj⟩
  have he : 11 + (j.val - 11) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow011OK k
  unfold RouteRow011Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow011[j.val - 11]?.getD default)
    (blockIndex 11, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 11 (by decide)] using hk)
theorem RouteRow012Valid (j : Fin 339) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluing (present := flagsPresent) (blockIndex 12, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 327 := @Nat.sub_lt_sub_right j.val 339 12 h j.isLt
  let k : Fin 327 := ⟨j.val - 12, hj⟩
  have he : 12 + (j.val - 12) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow012OK k
  unfold RouteRow012Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow012[j.val - 12]?.getD default)
    (blockIndex 12, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 12 (by decide)] using hk)
theorem RouteRow013Valid (j : Fin 339) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluing (present := flagsPresent) (blockIndex 13, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 326 := @Nat.sub_lt_sub_right j.val 339 13 h j.isLt
  let k : Fin 326 := ⟨j.val - 13, hj⟩
  have he : 13 + (j.val - 13) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow013OK k
  unfold RouteRow013Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow013[j.val - 13]?.getD default)
    (blockIndex 13, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 13 (by decide)] using hk)
theorem RouteRow014Valid (j : Fin 339) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluing (present := flagsPresent) (blockIndex 14, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 325 := @Nat.sub_lt_sub_right j.val 339 14 h j.isLt
  let k : Fin 325 := ⟨j.val - 14, hj⟩
  have he : 14 + (j.val - 14) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow014OK k
  unfold RouteRow014Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow014[j.val - 14]?.getD default)
    (blockIndex 14, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 14 (by decide)] using hk)
theorem RouteRow015Valid (j : Fin 339) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluing (present := flagsPresent) (blockIndex 15, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 324 := @Nat.sub_lt_sub_right j.val 339 15 h j.isLt
  let k : Fin 324 := ⟨j.val - 15, hj⟩
  have he : 15 + (j.val - 15) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow015OK k
  unfold RouteRow015Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow015[j.val - 15]?.getD default)
    (blockIndex 15, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 15 (by decide)] using hk)
theorem RouteRow016Valid (j : Fin 339) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluing (present := flagsPresent) (blockIndex 16, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 323 := @Nat.sub_lt_sub_right j.val 339 16 h j.isLt
  let k : Fin 323 := ⟨j.val - 16, hj⟩
  have he : 16 + (j.val - 16) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow016OK k
  unfold RouteRow016Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow016[j.val - 16]?.getD default)
    (blockIndex 16, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 16 (by decide)] using hk)
theorem RouteRow017Valid (j : Fin 339) (h : 17 ≤ j.val) :
    let route := (RouteRow017[j.val - 17]?).getD default
    gluing (present := flagsPresent) (blockIndex 17, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 17 < 322 := @Nat.sub_lt_sub_right j.val 339 17 h j.isLt
  let k : Fin 322 := ⟨j.val - 17, hj⟩
  have he : 17 + (j.val - 17) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow017OK k
  unfold RouteRow017Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow017[j.val - 17]?.getD default)
    (blockIndex 17, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 17 (by decide)] using hk)
theorem RouteRow018Valid (j : Fin 339) (h : 18 ≤ j.val) :
    let route := (RouteRow018[j.val - 18]?).getD default
    gluing (present := flagsPresent) (blockIndex 18, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 18 < 321 := @Nat.sub_lt_sub_right j.val 339 18 h j.isLt
  let k : Fin 321 := ⟨j.val - 18, hj⟩
  have he : 18 + (j.val - 18) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow018OK k
  unfold RouteRow018Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow018[j.val - 18]?.getD default)
    (blockIndex 18, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 18 (by decide)] using hk)
theorem RouteRow019Valid (j : Fin 339) (h : 19 ≤ j.val) :
    let route := (RouteRow019[j.val - 19]?).getD default
    gluing (present := flagsPresent) (blockIndex 19, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 19 < 320 := @Nat.sub_lt_sub_right j.val 339 19 h j.isLt
  let k : Fin 320 := ⟨j.val - 19, hj⟩
  have he : 19 + (j.val - 19) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow019OK k
  unfold RouteRow019Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow019[j.val - 19]?.getD default)
    (blockIndex 19, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 19 (by decide)] using hk)
theorem RouteRow020Valid (j : Fin 339) (h : 20 ≤ j.val) :
    let route := (RouteRow020[j.val - 20]?).getD default
    gluing (present := flagsPresent) (blockIndex 20, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 20 < 319 := @Nat.sub_lt_sub_right j.val 339 20 h j.isLt
  let k : Fin 319 := ⟨j.val - 20, hj⟩
  have he : 20 + (j.val - 20) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow020OK k
  unfold RouteRow020Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow020[j.val - 20]?.getD default)
    (blockIndex 20, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 20 (by decide)] using hk)
theorem RouteRow021Valid (j : Fin 339) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluing (present := flagsPresent) (blockIndex 21, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 318 := @Nat.sub_lt_sub_right j.val 339 21 h j.isLt
  let k : Fin 318 := ⟨j.val - 21, hj⟩
  have he : 21 + (j.val - 21) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow021OK k
  unfold RouteRow021Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow021[j.val - 21]?.getD default)
    (blockIndex 21, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 21 (by decide)] using hk)
theorem RouteRow022Valid (j : Fin 339) (h : 22 ≤ j.val) :
    let route := (RouteRow022[j.val - 22]?).getD default
    gluing (present := flagsPresent) (blockIndex 22, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 22 < 317 := @Nat.sub_lt_sub_right j.val 339 22 h j.isLt
  let k : Fin 317 := ⟨j.val - 22, hj⟩
  have he : 22 + (j.val - 22) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow022OK k
  unfold RouteRow022Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow022[j.val - 22]?.getD default)
    (blockIndex 22, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 22 (by decide)] using hk)
theorem RouteRow023Valid (j : Fin 339) (h : 23 ≤ j.val) :
    let route := (RouteRow023[j.val - 23]?).getD default
    gluing (present := flagsPresent) (blockIndex 23, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 23 < 316 := @Nat.sub_lt_sub_right j.val 339 23 h j.isLt
  let k : Fin 316 := ⟨j.val - 23, hj⟩
  have he : 23 + (j.val - 23) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow023OK k
  unfold RouteRow023Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow023[j.val - 23]?.getD default)
    (blockIndex 23, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 23 (by decide)] using hk)
theorem RouteRow024Valid (j : Fin 339) (h : 24 ≤ j.val) :
    let route := (RouteRow024[j.val - 24]?).getD default
    gluing (present := flagsPresent) (blockIndex 24, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 24 < 315 := @Nat.sub_lt_sub_right j.val 339 24 h j.isLt
  let k : Fin 315 := ⟨j.val - 24, hj⟩
  have he : 24 + (j.val - 24) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow024OK k
  unfold RouteRow024Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow024[j.val - 24]?.getD default)
    (blockIndex 24, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 24 (by decide)] using hk)
theorem RouteRow025Valid (j : Fin 339) (h : 25 ≤ j.val) :
    let route := (RouteRow025[j.val - 25]?).getD default
    gluing (present := flagsPresent) (blockIndex 25, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 25 < 314 := @Nat.sub_lt_sub_right j.val 339 25 h j.isLt
  let k : Fin 314 := ⟨j.val - 25, hj⟩
  have he : 25 + (j.val - 25) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow025OK k
  unfold RouteRow025Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow025[j.val - 25]?.getD default)
    (blockIndex 25, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 25 (by decide)] using hk)
theorem RouteRow026Valid (j : Fin 339) (h : 26 ≤ j.val) :
    let route := (RouteRow026[j.val - 26]?).getD default
    gluing (present := flagsPresent) (blockIndex 26, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 26 < 313 := @Nat.sub_lt_sub_right j.val 339 26 h j.isLt
  let k : Fin 313 := ⟨j.val - 26, hj⟩
  have he : 26 + (j.val - 26) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow026OK k
  unfold RouteRow026Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow026[j.val - 26]?.getD default)
    (blockIndex 26, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 26 (by decide)] using hk)
theorem RouteRow027Valid (j : Fin 339) (h : 27 ≤ j.val) :
    let route := (RouteRow027[j.val - 27]?).getD default
    gluing (present := flagsPresent) (blockIndex 27, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 27 < 312 := @Nat.sub_lt_sub_right j.val 339 27 h j.isLt
  let k : Fin 312 := ⟨j.val - 27, hj⟩
  have he : 27 + (j.val - 27) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow027OK k
  unfold RouteRow027Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow027[j.val - 27]?.getD default)
    (blockIndex 27, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 27 (by decide)] using hk)
theorem RouteRow028Valid (j : Fin 339) (h : 28 ≤ j.val) :
    let route := (RouteRow028[j.val - 28]?).getD default
    gluing (present := flagsPresent) (blockIndex 28, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 28 < 311 := @Nat.sub_lt_sub_right j.val 339 28 h j.isLt
  let k : Fin 311 := ⟨j.val - 28, hj⟩
  have he : 28 + (j.val - 28) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow028OK k
  unfold RouteRow028Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow028[j.val - 28]?.getD default)
    (blockIndex 28, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 28 (by decide)] using hk)
theorem RouteRow029Valid (j : Fin 339) (h : 29 ≤ j.val) :
    let route := (RouteRow029[j.val - 29]?).getD default
    gluing (present := flagsPresent) (blockIndex 29, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 29 < 310 := @Nat.sub_lt_sub_right j.val 339 29 h j.isLt
  let k : Fin 310 := ⟨j.val - 29, hj⟩
  have he : 29 + (j.val - 29) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow029OK k
  unfold RouteRow029Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow029[j.val - 29]?.getD default)
    (blockIndex 29, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 29 (by decide)] using hk)
theorem RouteRow030Valid (j : Fin 339) (h : 30 ≤ j.val) :
    let route := (RouteRow030[j.val - 30]?).getD default
    gluing (present := flagsPresent) (blockIndex 30, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 30 < 309 := @Nat.sub_lt_sub_right j.val 339 30 h j.isLt
  let k : Fin 309 := ⟨j.val - 30, hj⟩
  have he : 30 + (j.val - 30) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow030OK k
  unfold RouteRow030Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow030[j.val - 30]?.getD default)
    (blockIndex 30, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 30 (by decide)] using hk)
theorem RouteRow031Valid (j : Fin 339) (h : 31 ≤ j.val) :
    let route := (RouteRow031[j.val - 31]?).getD default
    gluing (present := flagsPresent) (blockIndex 31, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 31 < 308 := @Nat.sub_lt_sub_right j.val 339 31 h j.isLt
  let k : Fin 308 := ⟨j.val - 31, hj⟩
  have he : 31 + (j.val - 31) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow031OK k
  unfold RouteRow031Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow031[j.val - 31]?.getD default)
    (blockIndex 31, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 31 (by decide)] using hk)
theorem RouteRow032Valid (j : Fin 339) (h : 32 ≤ j.val) :
    let route := (RouteRow032[j.val - 32]?).getD default
    gluing (present := flagsPresent) (blockIndex 32, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 32 < 307 := @Nat.sub_lt_sub_right j.val 339 32 h j.isLt
  let k : Fin 307 := ⟨j.val - 32, hj⟩
  have he : 32 + (j.val - 32) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow032OK k
  unfold RouteRow032Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow032[j.val - 32]?.getD default)
    (blockIndex 32, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 32 (by decide)] using hk)
theorem RouteRow033Valid (j : Fin 339) (h : 33 ≤ j.val) :
    let route := (RouteRow033[j.val - 33]?).getD default
    gluing (present := flagsPresent) (blockIndex 33, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 33 < 306 := @Nat.sub_lt_sub_right j.val 339 33 h j.isLt
  let k : Fin 306 := ⟨j.val - 33, hj⟩
  have he : 33 + (j.val - 33) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow033OK k
  unfold RouteRow033Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow033[j.val - 33]?.getD default)
    (blockIndex 33, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 33 (by decide)] using hk)
theorem RouteRow034Valid (j : Fin 339) (h : 34 ≤ j.val) :
    let route := (RouteRow034[j.val - 34]?).getD default
    gluing (present := flagsPresent) (blockIndex 34, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 34 < 305 := @Nat.sub_lt_sub_right j.val 339 34 h j.isLt
  let k : Fin 305 := ⟨j.val - 34, hj⟩
  have he : 34 + (j.val - 34) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow034OK k
  unfold RouteRow034Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow034[j.val - 34]?.getD default)
    (blockIndex 34, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 34 (by decide)] using hk)
theorem RouteRow035Valid (j : Fin 339) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluing (present := flagsPresent) (blockIndex 35, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 304 := @Nat.sub_lt_sub_right j.val 339 35 h j.isLt
  let k : Fin 304 := ⟨j.val - 35, hj⟩
  have he : 35 + (j.val - 35) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow035OK k
  unfold RouteRow035Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow035[j.val - 35]?.getD default)
    (blockIndex 35, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 35 (by decide)] using hk)
theorem RouteRow036Valid (j : Fin 339) (h : 36 ≤ j.val) :
    let route := (RouteRow036[j.val - 36]?).getD default
    gluing (present := flagsPresent) (blockIndex 36, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 36 < 303 := @Nat.sub_lt_sub_right j.val 339 36 h j.isLt
  let k : Fin 303 := ⟨j.val - 36, hj⟩
  have he : 36 + (j.val - 36) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow036OK k
  unfold RouteRow036Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow036[j.val - 36]?.getD default)
    (blockIndex 36, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 36 (by decide)] using hk)
theorem RouteRow037Valid (j : Fin 339) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluing (present := flagsPresent) (blockIndex 37, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 302 := @Nat.sub_lt_sub_right j.val 339 37 h j.isLt
  let k : Fin 302 := ⟨j.val - 37, hj⟩
  have he : 37 + (j.val - 37) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow037OK k
  unfold RouteRow037Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow037[j.val - 37]?.getD default)
    (blockIndex 37, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 37 (by decide)] using hk)
theorem RouteRow038Valid (j : Fin 339) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluing (present := flagsPresent) (blockIndex 38, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 301 := @Nat.sub_lt_sub_right j.val 339 38 h j.isLt
  let k : Fin 301 := ⟨j.val - 38, hj⟩
  have he : 38 + (j.val - 38) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow038OK k
  unfold RouteRow038Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow038[j.val - 38]?.getD default)
    (blockIndex 38, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 38 (by decide)] using hk)
theorem RouteRow039Valid (j : Fin 339) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluing (present := flagsPresent) (blockIndex 39, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 300 := @Nat.sub_lt_sub_right j.val 339 39 h j.isLt
  let k : Fin 300 := ⟨j.val - 39, hj⟩
  have he : 39 + (j.val - 39) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow039OK k
  unfold RouteRow039Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow039[j.val - 39]?.getD default)
    (blockIndex 39, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 39 (by decide)] using hk)
theorem RouteRow040Valid (j : Fin 339) (h : 40 ≤ j.val) :
    let route := (RouteRow040[j.val - 40]?).getD default
    gluing (present := flagsPresent) (blockIndex 40, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 40 < 299 := @Nat.sub_lt_sub_right j.val 339 40 h j.isLt
  let k : Fin 299 := ⟨j.val - 40, hj⟩
  have he : 40 + (j.val - 40) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow040OK k
  unfold RouteRow040Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow040[j.val - 40]?.getD default)
    (blockIndex 40, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 40 (by decide)] using hk)
theorem RouteRow041Valid (j : Fin 339) (h : 41 ≤ j.val) :
    let route := (RouteRow041[j.val - 41]?).getD default
    gluing (present := flagsPresent) (blockIndex 41, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 41 < 298 := @Nat.sub_lt_sub_right j.val 339 41 h j.isLt
  let k : Fin 298 := ⟨j.val - 41, hj⟩
  have he : 41 + (j.val - 41) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow041OK k
  unfold RouteRow041Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow041[j.val - 41]?.getD default)
    (blockIndex 41, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 41 (by decide)] using hk)
theorem RouteRow042Valid (j : Fin 339) (h : 42 ≤ j.val) :
    let route := (RouteRow042[j.val - 42]?).getD default
    gluing (present := flagsPresent) (blockIndex 42, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 42 < 297 := @Nat.sub_lt_sub_right j.val 339 42 h j.isLt
  let k : Fin 297 := ⟨j.val - 42, hj⟩
  have he : 42 + (j.val - 42) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow042OK k
  unfold RouteRow042Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow042[j.val - 42]?.getD default)
    (blockIndex 42, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 42 (by decide)] using hk)
theorem RouteRow043Valid (j : Fin 339) (h : 43 ≤ j.val) :
    let route := (RouteRow043[j.val - 43]?).getD default
    gluing (present := flagsPresent) (blockIndex 43, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 43 < 296 := @Nat.sub_lt_sub_right j.val 339 43 h j.isLt
  let k : Fin 296 := ⟨j.val - 43, hj⟩
  have he : 43 + (j.val - 43) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow043OK k
  unfold RouteRow043Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow043[j.val - 43]?.getD default)
    (blockIndex 43, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 43 (by decide)] using hk)
theorem RouteRow044Valid (j : Fin 339) (h : 44 ≤ j.val) :
    let route := (RouteRow044[j.val - 44]?).getD default
    gluing (present := flagsPresent) (blockIndex 44, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 44 < 295 := @Nat.sub_lt_sub_right j.val 339 44 h j.isLt
  let k : Fin 295 := ⟨j.val - 44, hj⟩
  have he : 44 + (j.val - 44) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow044OK k
  unfold RouteRow044Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow044[j.val - 44]?.getD default)
    (blockIndex 44, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 44 (by decide)] using hk)
theorem RouteRow045Valid (j : Fin 339) (h : 45 ≤ j.val) :
    let route := (RouteRow045[j.val - 45]?).getD default
    gluing (present := flagsPresent) (blockIndex 45, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 45 < 294 := @Nat.sub_lt_sub_right j.val 339 45 h j.isLt
  let k : Fin 294 := ⟨j.val - 45, hj⟩
  have he : 45 + (j.val - 45) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow045OK k
  unfold RouteRow045Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow045[j.val - 45]?.getD default)
    (blockIndex 45, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 45 (by decide)] using hk)
theorem RouteRow046Valid (j : Fin 339) (h : 46 ≤ j.val) :
    let route := (RouteRow046[j.val - 46]?).getD default
    gluing (present := flagsPresent) (blockIndex 46, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 46 < 293 := @Nat.sub_lt_sub_right j.val 339 46 h j.isLt
  let k : Fin 293 := ⟨j.val - 46, hj⟩
  have he : 46 + (j.val - 46) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow046OK k
  unfold RouteRow046Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow046[j.val - 46]?.getD default)
    (blockIndex 46, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 46 (by decide)] using hk)
theorem RouteRow047Valid (j : Fin 339) (h : 47 ≤ j.val) :
    let route := (RouteRow047[j.val - 47]?).getD default
    gluing (present := flagsPresent) (blockIndex 47, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 47 < 292 := @Nat.sub_lt_sub_right j.val 339 47 h j.isLt
  let k : Fin 292 := ⟨j.val - 47, hj⟩
  have he : 47 + (j.val - 47) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow047OK k
  unfold RouteRow047Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow047[j.val - 47]?.getD default)
    (blockIndex 47, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 47 (by decide)] using hk)
theorem RouteRow048Valid (j : Fin 339) (h : 48 ≤ j.val) :
    let route := (RouteRow048[j.val - 48]?).getD default
    gluing (present := flagsPresent) (blockIndex 48, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 48 < 291 := @Nat.sub_lt_sub_right j.val 339 48 h j.isLt
  let k : Fin 291 := ⟨j.val - 48, hj⟩
  have he : 48 + (j.val - 48) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow048OK k
  unfold RouteRow048Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow048[j.val - 48]?.getD default)
    (blockIndex 48, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 48 (by decide)] using hk)
theorem RouteRow049Valid (j : Fin 339) (h : 49 ≤ j.val) :
    let route := (RouteRow049[j.val - 49]?).getD default
    gluing (present := flagsPresent) (blockIndex 49, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 49 < 290 := @Nat.sub_lt_sub_right j.val 339 49 h j.isLt
  let k : Fin 290 := ⟨j.val - 49, hj⟩
  have he : 49 + (j.val - 49) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow049OK k
  unfold RouteRow049Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow049[j.val - 49]?.getD default)
    (blockIndex 49, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 49 (by decide)] using hk)
theorem RouteRow050Valid (j : Fin 339) (h : 50 ≤ j.val) :
    let route := (RouteRow050[j.val - 50]?).getD default
    gluing (present := flagsPresent) (blockIndex 50, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 50 < 289 := @Nat.sub_lt_sub_right j.val 339 50 h j.isLt
  let k : Fin 289 := ⟨j.val - 50, hj⟩
  have he : 50 + (j.val - 50) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow050OK k
  unfold RouteRow050Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow050[j.val - 50]?.getD default)
    (blockIndex 50, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 50 (by decide)] using hk)
theorem RouteRow051Valid (j : Fin 339) (h : 51 ≤ j.val) :
    let route := (RouteRow051[j.val - 51]?).getD default
    gluing (present := flagsPresent) (blockIndex 51, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 51 < 288 := @Nat.sub_lt_sub_right j.val 339 51 h j.isLt
  let k : Fin 288 := ⟨j.val - 51, hj⟩
  have he : 51 + (j.val - 51) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow051OK k
  unfold RouteRow051Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow051[j.val - 51]?.getD default)
    (blockIndex 51, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 51 (by decide)] using hk)
theorem RouteRow052Valid (j : Fin 339) (h : 52 ≤ j.val) :
    let route := (RouteRow052[j.val - 52]?).getD default
    gluing (present := flagsPresent) (blockIndex 52, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 52 < 287 := @Nat.sub_lt_sub_right j.val 339 52 h j.isLt
  let k : Fin 287 := ⟨j.val - 52, hj⟩
  have he : 52 + (j.val - 52) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow052OK k
  unfold RouteRow052Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow052[j.val - 52]?.getD default)
    (blockIndex 52, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 52 (by decide)] using hk)
theorem RouteRow053Valid (j : Fin 339) (h : 53 ≤ j.val) :
    let route := (RouteRow053[j.val - 53]?).getD default
    gluing (present := flagsPresent) (blockIndex 53, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 53 < 286 := @Nat.sub_lt_sub_right j.val 339 53 h j.isLt
  let k : Fin 286 := ⟨j.val - 53, hj⟩
  have he : 53 + (j.val - 53) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow053OK k
  unfold RouteRow053Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow053[j.val - 53]?.getD default)
    (blockIndex 53, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 53 (by decide)] using hk)
theorem RouteRow054Valid (j : Fin 339) (h : 54 ≤ j.val) :
    let route := (RouteRow054[j.val - 54]?).getD default
    gluing (present := flagsPresent) (blockIndex 54, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 54 < 285 := @Nat.sub_lt_sub_right j.val 339 54 h j.isLt
  let k : Fin 285 := ⟨j.val - 54, hj⟩
  have he : 54 + (j.val - 54) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow054OK k
  unfold RouteRow054Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow054[j.val - 54]?.getD default)
    (blockIndex 54, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 54 (by decide)] using hk)
theorem RouteRow055Valid (j : Fin 339) (h : 55 ≤ j.val) :
    let route := (RouteRow055[j.val - 55]?).getD default
    gluing (present := flagsPresent) (blockIndex 55, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 55 < 284 := @Nat.sub_lt_sub_right j.val 339 55 h j.isLt
  let k : Fin 284 := ⟨j.val - 55, hj⟩
  have he : 55 + (j.val - 55) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow055OK k
  unfold RouteRow055Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow055[j.val - 55]?.getD default)
    (blockIndex 55, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 55 (by decide)] using hk)
theorem RouteRow056Valid (j : Fin 339) (h : 56 ≤ j.val) :
    let route := (RouteRow056[j.val - 56]?).getD default
    gluing (present := flagsPresent) (blockIndex 56, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 56 < 283 := @Nat.sub_lt_sub_right j.val 339 56 h j.isLt
  let k : Fin 283 := ⟨j.val - 56, hj⟩
  have he : 56 + (j.val - 56) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow056OK k
  unfold RouteRow056Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow056[j.val - 56]?.getD default)
    (blockIndex 56, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 56 (by decide)] using hk)
theorem RouteRow057Valid (j : Fin 339) (h : 57 ≤ j.val) :
    let route := (RouteRow057[j.val - 57]?).getD default
    gluing (present := flagsPresent) (blockIndex 57, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 57 < 282 := @Nat.sub_lt_sub_right j.val 339 57 h j.isLt
  let k : Fin 282 := ⟨j.val - 57, hj⟩
  have he : 57 + (j.val - 57) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow057OK k
  unfold RouteRow057Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow057[j.val - 57]?.getD default)
    (blockIndex 57, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 57 (by decide)] using hk)
theorem RouteRow058Valid (j : Fin 339) (h : 58 ≤ j.val) :
    let route := (RouteRow058[j.val - 58]?).getD default
    gluing (present := flagsPresent) (blockIndex 58, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 58 < 281 := @Nat.sub_lt_sub_right j.val 339 58 h j.isLt
  let k : Fin 281 := ⟨j.val - 58, hj⟩
  have he : 58 + (j.val - 58) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow058OK k
  unfold RouteRow058Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow058[j.val - 58]?.getD default)
    (blockIndex 58, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 58 (by decide)] using hk)
theorem RouteRow059Valid (j : Fin 339) (h : 59 ≤ j.val) :
    let route := (RouteRow059[j.val - 59]?).getD default
    gluing (present := flagsPresent) (blockIndex 59, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 59 < 280 := @Nat.sub_lt_sub_right j.val 339 59 h j.isLt
  let k : Fin 280 := ⟨j.val - 59, hj⟩
  have he : 59 + (j.val - 59) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow059OK k
  unfold RouteRow059Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow059[j.val - 59]?.getD default)
    (blockIndex 59, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 59 (by decide)] using hk)
theorem RouteRow060Valid (j : Fin 339) (h : 60 ≤ j.val) :
    let route := (RouteRow060[j.val - 60]?).getD default
    gluing (present := flagsPresent) (blockIndex 60, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 60 < 279 := @Nat.sub_lt_sub_right j.val 339 60 h j.isLt
  let k : Fin 279 := ⟨j.val - 60, hj⟩
  have he : 60 + (j.val - 60) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow060OK k
  unfold RouteRow060Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow060[j.val - 60]?.getD default)
    (blockIndex 60, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 60 (by decide)] using hk)
theorem RouteRow061Valid (j : Fin 339) (h : 61 ≤ j.val) :
    let route := (RouteRow061[j.val - 61]?).getD default
    gluing (present := flagsPresent) (blockIndex 61, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 61 < 278 := @Nat.sub_lt_sub_right j.val 339 61 h j.isLt
  let k : Fin 278 := ⟨j.val - 61, hj⟩
  have he : 61 + (j.val - 61) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow061OK k
  unfold RouteRow061Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow061[j.val - 61]?.getD default)
    (blockIndex 61, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 61 (by decide)] using hk)
theorem RouteRow062Valid (j : Fin 339) (h : 62 ≤ j.val) :
    let route := (RouteRow062[j.val - 62]?).getD default
    gluing (present := flagsPresent) (blockIndex 62, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 62 < 277 := @Nat.sub_lt_sub_right j.val 339 62 h j.isLt
  let k : Fin 277 := ⟨j.val - 62, hj⟩
  have he : 62 + (j.val - 62) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow062OK k
  unfold RouteRow062Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow062[j.val - 62]?.getD default)
    (blockIndex 62, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 62 (by decide)] using hk)
theorem RouteRow063Valid (j : Fin 339) (h : 63 ≤ j.val) :
    let route := (RouteRow063[j.val - 63]?).getD default
    gluing (present := flagsPresent) (blockIndex 63, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 63 < 276 := @Nat.sub_lt_sub_right j.val 339 63 h j.isLt
  let k : Fin 276 := ⟨j.val - 63, hj⟩
  have he : 63 + (j.val - 63) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow063OK k
  unfold RouteRow063Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow063[j.val - 63]?.getD default)
    (blockIndex 63, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 63 (by decide)] using hk)
theorem RouteRow064Valid (j : Fin 339) (h : 64 ≤ j.val) :
    let route := (RouteRow064[j.val - 64]?).getD default
    gluing (present := flagsPresent) (blockIndex 64, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 64 < 275 := @Nat.sub_lt_sub_right j.val 339 64 h j.isLt
  let k : Fin 275 := ⟨j.val - 64, hj⟩
  have he : 64 + (j.val - 64) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow064OK k
  unfold RouteRow064Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow064[j.val - 64]?.getD default)
    (blockIndex 64, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 64 (by decide)] using hk)
theorem RouteRow065Valid (j : Fin 339) (h : 65 ≤ j.val) :
    let route := (RouteRow065[j.val - 65]?).getD default
    gluing (present := flagsPresent) (blockIndex 65, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 65 < 274 := @Nat.sub_lt_sub_right j.val 339 65 h j.isLt
  let k : Fin 274 := ⟨j.val - 65, hj⟩
  have he : 65 + (j.val - 65) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow065OK k
  unfold RouteRow065Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow065[j.val - 65]?.getD default)
    (blockIndex 65, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 65 (by decide)] using hk)
theorem RouteRow066Valid (j : Fin 339) (h : 66 ≤ j.val) :
    let route := (RouteRow066[j.val - 66]?).getD default
    gluing (present := flagsPresent) (blockIndex 66, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 66 < 273 := @Nat.sub_lt_sub_right j.val 339 66 h j.isLt
  let k : Fin 273 := ⟨j.val - 66, hj⟩
  have he : 66 + (j.val - 66) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow066OK k
  unfold RouteRow066Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow066[j.val - 66]?.getD default)
    (blockIndex 66, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 66 (by decide)] using hk)
theorem RouteRow067Valid (j : Fin 339) (h : 67 ≤ j.val) :
    let route := (RouteRow067[j.val - 67]?).getD default
    gluing (present := flagsPresent) (blockIndex 67, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 67 < 272 := @Nat.sub_lt_sub_right j.val 339 67 h j.isLt
  let k : Fin 272 := ⟨j.val - 67, hj⟩
  have he : 67 + (j.val - 67) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow067OK k
  unfold RouteRow067Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow067[j.val - 67]?.getD default)
    (blockIndex 67, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 67 (by decide)] using hk)
theorem RouteRow068Valid (j : Fin 339) (h : 68 ≤ j.val) :
    let route := (RouteRow068[j.val - 68]?).getD default
    gluing (present := flagsPresent) (blockIndex 68, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 68 < 271 := @Nat.sub_lt_sub_right j.val 339 68 h j.isLt
  let k : Fin 271 := ⟨j.val - 68, hj⟩
  have he : 68 + (j.val - 68) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow068OK k
  unfold RouteRow068Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow068[j.val - 68]?.getD default)
    (blockIndex 68, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 68 (by decide)] using hk)
theorem RouteRow069Valid (j : Fin 339) (h : 69 ≤ j.val) :
    let route := (RouteRow069[j.val - 69]?).getD default
    gluing (present := flagsPresent) (blockIndex 69, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 69 < 270 := @Nat.sub_lt_sub_right j.val 339 69 h j.isLt
  let k : Fin 270 := ⟨j.val - 69, hj⟩
  have he : 69 + (j.val - 69) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow069OK k
  unfold RouteRow069Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow069[j.val - 69]?.getD default)
    (blockIndex 69, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 69 (by decide)] using hk)
theorem RouteRow070Valid (j : Fin 339) (h : 70 ≤ j.val) :
    let route := (RouteRow070[j.val - 70]?).getD default
    gluing (present := flagsPresent) (blockIndex 70, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 70 < 269 := @Nat.sub_lt_sub_right j.val 339 70 h j.isLt
  let k : Fin 269 := ⟨j.val - 70, hj⟩
  have he : 70 + (j.val - 70) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow070OK k
  unfold RouteRow070Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow070[j.val - 70]?.getD default)
    (blockIndex 70, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 70 (by decide)] using hk)
theorem RouteRow071Valid (j : Fin 339) (h : 71 ≤ j.val) :
    let route := (RouteRow071[j.val - 71]?).getD default
    gluing (present := flagsPresent) (blockIndex 71, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 71 < 268 := @Nat.sub_lt_sub_right j.val 339 71 h j.isLt
  let k : Fin 268 := ⟨j.val - 71, hj⟩
  have he : 71 + (j.val - 71) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow071OK k
  unfold RouteRow071Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow071[j.val - 71]?.getD default)
    (blockIndex 71, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 71 (by decide)] using hk)
theorem RouteRow072Valid (j : Fin 339) (h : 72 ≤ j.val) :
    let route := (RouteRow072[j.val - 72]?).getD default
    gluing (present := flagsPresent) (blockIndex 72, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 72 < 267 := @Nat.sub_lt_sub_right j.val 339 72 h j.isLt
  let k : Fin 267 := ⟨j.val - 72, hj⟩
  have he : 72 + (j.val - 72) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow072OK k
  unfold RouteRow072Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow072[j.val - 72]?.getD default)
    (blockIndex 72, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 72 (by decide)] using hk)
theorem RouteRow073Valid (j : Fin 339) (h : 73 ≤ j.val) :
    let route := (RouteRow073[j.val - 73]?).getD default
    gluing (present := flagsPresent) (blockIndex 73, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 73 < 266 := @Nat.sub_lt_sub_right j.val 339 73 h j.isLt
  let k : Fin 266 := ⟨j.val - 73, hj⟩
  have he : 73 + (j.val - 73) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow073OK k
  unfold RouteRow073Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow073[j.val - 73]?.getD default)
    (blockIndex 73, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 73 (by decide)] using hk)
theorem RouteRow074Valid (j : Fin 339) (h : 74 ≤ j.val) :
    let route := (RouteRow074[j.val - 74]?).getD default
    gluing (present := flagsPresent) (blockIndex 74, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 74 < 265 := @Nat.sub_lt_sub_right j.val 339 74 h j.isLt
  let k : Fin 265 := ⟨j.val - 74, hj⟩
  have he : 74 + (j.val - 74) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow074OK k
  unfold RouteRow074Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow074[j.val - 74]?.getD default)
    (blockIndex 74, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 74 (by decide)] using hk)
theorem RouteRow075Valid (j : Fin 339) (h : 75 ≤ j.val) :
    let route := (RouteRow075[j.val - 75]?).getD default
    gluing (present := flagsPresent) (blockIndex 75, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 75 < 264 := @Nat.sub_lt_sub_right j.val 339 75 h j.isLt
  let k : Fin 264 := ⟨j.val - 75, hj⟩
  have he : 75 + (j.val - 75) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow075OK k
  unfold RouteRow075Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow075[j.val - 75]?.getD default)
    (blockIndex 75, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 75 (by decide)] using hk)
theorem RouteRow076Valid (j : Fin 339) (h : 76 ≤ j.val) :
    let route := (RouteRow076[j.val - 76]?).getD default
    gluing (present := flagsPresent) (blockIndex 76, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 76 < 263 := @Nat.sub_lt_sub_right j.val 339 76 h j.isLt
  let k : Fin 263 := ⟨j.val - 76, hj⟩
  have he : 76 + (j.val - 76) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow076OK k
  unfold RouteRow076Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow076[j.val - 76]?.getD default)
    (blockIndex 76, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 76 (by decide)] using hk)
theorem RouteRow077Valid (j : Fin 339) (h : 77 ≤ j.val) :
    let route := (RouteRow077[j.val - 77]?).getD default
    gluing (present := flagsPresent) (blockIndex 77, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 77 < 262 := @Nat.sub_lt_sub_right j.val 339 77 h j.isLt
  let k : Fin 262 := ⟨j.val - 77, hj⟩
  have he : 77 + (j.val - 77) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow077OK k
  unfold RouteRow077Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow077[j.val - 77]?.getD default)
    (blockIndex 77, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 77 (by decide)] using hk)
theorem RouteRow078Valid (j : Fin 339) (h : 78 ≤ j.val) :
    let route := (RouteRow078[j.val - 78]?).getD default
    gluing (present := flagsPresent) (blockIndex 78, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 78 < 261 := @Nat.sub_lt_sub_right j.val 339 78 h j.isLt
  let k : Fin 261 := ⟨j.val - 78, hj⟩
  have he : 78 + (j.val - 78) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow078OK k
  unfold RouteRow078Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow078[j.val - 78]?.getD default)
    (blockIndex 78, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 78 (by decide)] using hk)
theorem RouteRow079Valid (j : Fin 339) (h : 79 ≤ j.val) :
    let route := (RouteRow079[j.val - 79]?).getD default
    gluing (present := flagsPresent) (blockIndex 79, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 79 < 260 := @Nat.sub_lt_sub_right j.val 339 79 h j.isLt
  let k : Fin 260 := ⟨j.val - 79, hj⟩
  have he : 79 + (j.val - 79) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow079OK k
  unfold RouteRow079Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow079[j.val - 79]?.getD default)
    (blockIndex 79, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 79 (by decide)] using hk)
theorem RouteRow080Valid (j : Fin 339) (h : 80 ≤ j.val) :
    let route := (RouteRow080[j.val - 80]?).getD default
    gluing (present := flagsPresent) (blockIndex 80, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 80 < 259 := @Nat.sub_lt_sub_right j.val 339 80 h j.isLt
  let k : Fin 259 := ⟨j.val - 80, hj⟩
  have he : 80 + (j.val - 80) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow080OK k
  unfold RouteRow080Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow080[j.val - 80]?.getD default)
    (blockIndex 80, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 80 (by decide)] using hk)
theorem RouteRow081Valid (j : Fin 339) (h : 81 ≤ j.val) :
    let route := (RouteRow081[j.val - 81]?).getD default
    gluing (present := flagsPresent) (blockIndex 81, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 81 < 258 := @Nat.sub_lt_sub_right j.val 339 81 h j.isLt
  let k : Fin 258 := ⟨j.val - 81, hj⟩
  have he : 81 + (j.val - 81) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow081OK k
  unfold RouteRow081Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow081[j.val - 81]?.getD default)
    (blockIndex 81, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 81 (by decide)] using hk)
theorem RouteRow082Valid (j : Fin 339) (h : 82 ≤ j.val) :
    let route := (RouteRow082[j.val - 82]?).getD default
    gluing (present := flagsPresent) (blockIndex 82, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 82 < 257 := @Nat.sub_lt_sub_right j.val 339 82 h j.isLt
  let k : Fin 257 := ⟨j.val - 82, hj⟩
  have he : 82 + (j.val - 82) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow082OK k
  unfold RouteRow082Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow082[j.val - 82]?.getD default)
    (blockIndex 82, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 82 (by decide)] using hk)
theorem RouteRow083Valid (j : Fin 339) (h : 83 ≤ j.val) :
    let route := (RouteRow083[j.val - 83]?).getD default
    gluing (present := flagsPresent) (blockIndex 83, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 83 < 256 := @Nat.sub_lt_sub_right j.val 339 83 h j.isLt
  let k : Fin 256 := ⟨j.val - 83, hj⟩
  have he : 83 + (j.val - 83) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow083OK k
  unfold RouteRow083Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow083[j.val - 83]?.getD default)
    (blockIndex 83, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 83 (by decide)] using hk)
theorem RouteRow084Valid (j : Fin 339) (h : 84 ≤ j.val) :
    let route := (RouteRow084[j.val - 84]?).getD default
    gluing (present := flagsPresent) (blockIndex 84, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 84 < 255 := @Nat.sub_lt_sub_right j.val 339 84 h j.isLt
  let k : Fin 255 := ⟨j.val - 84, hj⟩
  have he : 84 + (j.val - 84) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow084OK k
  unfold RouteRow084Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow084[j.val - 84]?.getD default)
    (blockIndex 84, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 84 (by decide)] using hk)
theorem RouteRow085Valid (j : Fin 339) (h : 85 ≤ j.val) :
    let route := (RouteRow085[j.val - 85]?).getD default
    gluing (present := flagsPresent) (blockIndex 85, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 85 < 254 := @Nat.sub_lt_sub_right j.val 339 85 h j.isLt
  let k : Fin 254 := ⟨j.val - 85, hj⟩
  have he : 85 + (j.val - 85) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow085OK k
  unfold RouteRow085Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow085[j.val - 85]?.getD default)
    (blockIndex 85, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 85 (by decide)] using hk)
theorem RouteRow086Valid (j : Fin 339) (h : 86 ≤ j.val) :
    let route := (RouteRow086[j.val - 86]?).getD default
    gluing (present := flagsPresent) (blockIndex 86, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 86 < 253 := @Nat.sub_lt_sub_right j.val 339 86 h j.isLt
  let k : Fin 253 := ⟨j.val - 86, hj⟩
  have he : 86 + (j.val - 86) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow086OK k
  unfold RouteRow086Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow086[j.val - 86]?.getD default)
    (blockIndex 86, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 86 (by decide)] using hk)
theorem RouteRow087Valid (j : Fin 339) (h : 87 ≤ j.val) :
    let route := (RouteRow087[j.val - 87]?).getD default
    gluing (present := flagsPresent) (blockIndex 87, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 87 < 252 := @Nat.sub_lt_sub_right j.val 339 87 h j.isLt
  let k : Fin 252 := ⟨j.val - 87, hj⟩
  have he : 87 + (j.val - 87) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow087OK k
  unfold RouteRow087Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow087[j.val - 87]?.getD default)
    (blockIndex 87, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 87 (by decide)] using hk)
theorem RouteRow088Valid (j : Fin 339) (h : 88 ≤ j.val) :
    let route := (RouteRow088[j.val - 88]?).getD default
    gluing (present := flagsPresent) (blockIndex 88, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 88 < 251 := @Nat.sub_lt_sub_right j.val 339 88 h j.isLt
  let k : Fin 251 := ⟨j.val - 88, hj⟩
  have he : 88 + (j.val - 88) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow088OK k
  unfold RouteRow088Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow088[j.val - 88]?.getD default)
    (blockIndex 88, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 88 (by decide)] using hk)
theorem RouteRow089Valid (j : Fin 339) (h : 89 ≤ j.val) :
    let route := (RouteRow089[j.val - 89]?).getD default
    gluing (present := flagsPresent) (blockIndex 89, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 89 < 250 := @Nat.sub_lt_sub_right j.val 339 89 h j.isLt
  let k : Fin 250 := ⟨j.val - 89, hj⟩
  have he : 89 + (j.val - 89) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow089OK k
  unfold RouteRow089Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow089[j.val - 89]?.getD default)
    (blockIndex 89, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 89 (by decide)] using hk)
theorem RouteRow090Valid (j : Fin 339) (h : 90 ≤ j.val) :
    let route := (RouteRow090[j.val - 90]?).getD default
    gluing (present := flagsPresent) (blockIndex 90, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 90 < 249 := @Nat.sub_lt_sub_right j.val 339 90 h j.isLt
  let k : Fin 249 := ⟨j.val - 90, hj⟩
  have he : 90 + (j.val - 90) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow090OK k
  unfold RouteRow090Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow090[j.val - 90]?.getD default)
    (blockIndex 90, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 90 (by decide)] using hk)
theorem RouteRow091Valid (j : Fin 339) (h : 91 ≤ j.val) :
    let route := (RouteRow091[j.val - 91]?).getD default
    gluing (present := flagsPresent) (blockIndex 91, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 91 < 248 := @Nat.sub_lt_sub_right j.val 339 91 h j.isLt
  let k : Fin 248 := ⟨j.val - 91, hj⟩
  have he : 91 + (j.val - 91) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow091OK k
  unfold RouteRow091Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow091[j.val - 91]?.getD default)
    (blockIndex 91, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 91 (by decide)] using hk)
theorem RouteRow092Valid (j : Fin 339) (h : 92 ≤ j.val) :
    let route := (RouteRow092[j.val - 92]?).getD default
    gluing (present := flagsPresent) (blockIndex 92, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 92 < 247 := @Nat.sub_lt_sub_right j.val 339 92 h j.isLt
  let k : Fin 247 := ⟨j.val - 92, hj⟩
  have he : 92 + (j.val - 92) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow092OK k
  unfold RouteRow092Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow092[j.val - 92]?.getD default)
    (blockIndex 92, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 92 (by decide)] using hk)
theorem RouteRow093Valid (j : Fin 339) (h : 93 ≤ j.val) :
    let route := (RouteRow093[j.val - 93]?).getD default
    gluing (present := flagsPresent) (blockIndex 93, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 93 < 246 := @Nat.sub_lt_sub_right j.val 339 93 h j.isLt
  let k : Fin 246 := ⟨j.val - 93, hj⟩
  have he : 93 + (j.val - 93) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow093OK k
  unfold RouteRow093Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow093[j.val - 93]?.getD default)
    (blockIndex 93, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 93 (by decide)] using hk)
theorem RouteRow094Valid (j : Fin 339) (h : 94 ≤ j.val) :
    let route := (RouteRow094[j.val - 94]?).getD default
    gluing (present := flagsPresent) (blockIndex 94, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 94 < 245 := @Nat.sub_lt_sub_right j.val 339 94 h j.isLt
  let k : Fin 245 := ⟨j.val - 94, hj⟩
  have he : 94 + (j.val - 94) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow094OK k
  unfold RouteRow094Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow094[j.val - 94]?.getD default)
    (blockIndex 94, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 94 (by decide)] using hk)
theorem RouteRow095Valid (j : Fin 339) (h : 95 ≤ j.val) :
    let route := (RouteRow095[j.val - 95]?).getD default
    gluing (present := flagsPresent) (blockIndex 95, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 95 < 244 := @Nat.sub_lt_sub_right j.val 339 95 h j.isLt
  let k : Fin 244 := ⟨j.val - 95, hj⟩
  have he : 95 + (j.val - 95) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow095OK k
  unfold RouteRow095Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow095[j.val - 95]?.getD default)
    (blockIndex 95, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 95 (by decide)] using hk)
theorem RouteRow096Valid (j : Fin 339) (h : 96 ≤ j.val) :
    let route := (RouteRow096[j.val - 96]?).getD default
    gluing (present := flagsPresent) (blockIndex 96, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 96 < 243 := @Nat.sub_lt_sub_right j.val 339 96 h j.isLt
  let k : Fin 243 := ⟨j.val - 96, hj⟩
  have he : 96 + (j.val - 96) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow096OK k
  unfold RouteRow096Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow096[j.val - 96]?.getD default)
    (blockIndex 96, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 96 (by decide)] using hk)
theorem RouteRow097Valid (j : Fin 339) (h : 97 ≤ j.val) :
    let route := (RouteRow097[j.val - 97]?).getD default
    gluing (present := flagsPresent) (blockIndex 97, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 97 < 242 := @Nat.sub_lt_sub_right j.val 339 97 h j.isLt
  let k : Fin 242 := ⟨j.val - 97, hj⟩
  have he : 97 + (j.val - 97) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow097OK k
  unfold RouteRow097Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow097[j.val - 97]?.getD default)
    (blockIndex 97, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 97 (by decide)] using hk)
theorem RouteRow098Valid (j : Fin 339) (h : 98 ≤ j.val) :
    let route := (RouteRow098[j.val - 98]?).getD default
    gluing (present := flagsPresent) (blockIndex 98, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 98 < 241 := @Nat.sub_lt_sub_right j.val 339 98 h j.isLt
  let k : Fin 241 := ⟨j.val - 98, hj⟩
  have he : 98 + (j.val - 98) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow098OK k
  unfold RouteRow098Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow098[j.val - 98]?.getD default)
    (blockIndex 98, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 98 (by decide)] using hk)
theorem RouteRow099Valid (j : Fin 339) (h : 99 ≤ j.val) :
    let route := (RouteRow099[j.val - 99]?).getD default
    gluing (present := flagsPresent) (blockIndex 99, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 99 < 240 := @Nat.sub_lt_sub_right j.val 339 99 h j.isLt
  let k : Fin 240 := ⟨j.val - 99, hj⟩
  have he : 99 + (j.val - 99) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow099OK k
  unfold RouteRow099Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow099[j.val - 99]?.getD default)
    (blockIndex 99, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 99 (by decide)] using hk)
theorem RouteRow100Valid (j : Fin 339) (h : 100 ≤ j.val) :
    let route := (RouteRow100[j.val - 100]?).getD default
    gluing (present := flagsPresent) (blockIndex 100, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 100 < 239 := @Nat.sub_lt_sub_right j.val 339 100 h j.isLt
  let k : Fin 239 := ⟨j.val - 100, hj⟩
  have he : 100 + (j.val - 100) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow100OK k
  unfold RouteRow100Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow100[j.val - 100]?.getD default)
    (blockIndex 100, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 100 (by decide)] using hk)
theorem RouteRow101Valid (j : Fin 339) (h : 101 ≤ j.val) :
    let route := (RouteRow101[j.val - 101]?).getD default
    gluing (present := flagsPresent) (blockIndex 101, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 101 < 238 := @Nat.sub_lt_sub_right j.val 339 101 h j.isLt
  let k : Fin 238 := ⟨j.val - 101, hj⟩
  have he : 101 + (j.val - 101) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow101OK k
  unfold RouteRow101Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow101[j.val - 101]?.getD default)
    (blockIndex 101, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 101 (by decide)] using hk)
theorem RouteRow102Valid (j : Fin 339) (h : 102 ≤ j.val) :
    let route := (RouteRow102[j.val - 102]?).getD default
    gluing (present := flagsPresent) (blockIndex 102, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 102 < 237 := @Nat.sub_lt_sub_right j.val 339 102 h j.isLt
  let k : Fin 237 := ⟨j.val - 102, hj⟩
  have he : 102 + (j.val - 102) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow102OK k
  unfold RouteRow102Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow102[j.val - 102]?.getD default)
    (blockIndex 102, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 102 (by decide)] using hk)
theorem RouteRow103Valid (j : Fin 339) (h : 103 ≤ j.val) :
    let route := (RouteRow103[j.val - 103]?).getD default
    gluing (present := flagsPresent) (blockIndex 103, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 103 < 236 := @Nat.sub_lt_sub_right j.val 339 103 h j.isLt
  let k : Fin 236 := ⟨j.val - 103, hj⟩
  have he : 103 + (j.val - 103) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow103OK k
  unfold RouteRow103Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow103[j.val - 103]?.getD default)
    (blockIndex 103, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 103 (by decide)] using hk)
theorem RouteRow104Valid (j : Fin 339) (h : 104 ≤ j.val) :
    let route := (RouteRow104[j.val - 104]?).getD default
    gluing (present := flagsPresent) (blockIndex 104, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 104 < 235 := @Nat.sub_lt_sub_right j.val 339 104 h j.isLt
  let k : Fin 235 := ⟨j.val - 104, hj⟩
  have he : 104 + (j.val - 104) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow104OK k
  unfold RouteRow104Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow104[j.val - 104]?.getD default)
    (blockIndex 104, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 104 (by decide)] using hk)
theorem RouteRow105Valid (j : Fin 339) (h : 105 ≤ j.val) :
    let route := (RouteRow105[j.val - 105]?).getD default
    gluing (present := flagsPresent) (blockIndex 105, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 105 < 234 := @Nat.sub_lt_sub_right j.val 339 105 h j.isLt
  let k : Fin 234 := ⟨j.val - 105, hj⟩
  have he : 105 + (j.val - 105) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow105OK k
  unfold RouteRow105Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow105[j.val - 105]?.getD default)
    (blockIndex 105, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 105 (by decide)] using hk)
theorem RouteRow106Valid (j : Fin 339) (h : 106 ≤ j.val) :
    let route := (RouteRow106[j.val - 106]?).getD default
    gluing (present := flagsPresent) (blockIndex 106, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 106 < 233 := @Nat.sub_lt_sub_right j.val 339 106 h j.isLt
  let k : Fin 233 := ⟨j.val - 106, hj⟩
  have he : 106 + (j.val - 106) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow106OK k
  unfold RouteRow106Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow106[j.val - 106]?.getD default)
    (blockIndex 106, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 106 (by decide)] using hk)
theorem RouteRow107Valid (j : Fin 339) (h : 107 ≤ j.val) :
    let route := (RouteRow107[j.val - 107]?).getD default
    gluing (present := flagsPresent) (blockIndex 107, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 107 < 232 := @Nat.sub_lt_sub_right j.val 339 107 h j.isLt
  let k : Fin 232 := ⟨j.val - 107, hj⟩
  have he : 107 + (j.val - 107) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow107OK k
  unfold RouteRow107Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow107[j.val - 107]?.getD default)
    (blockIndex 107, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 107 (by decide)] using hk)
theorem RouteRow108Valid (j : Fin 339) (h : 108 ≤ j.val) :
    let route := (RouteRow108[j.val - 108]?).getD default
    gluing (present := flagsPresent) (blockIndex 108, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 108 < 231 := @Nat.sub_lt_sub_right j.val 339 108 h j.isLt
  let k : Fin 231 := ⟨j.val - 108, hj⟩
  have he : 108 + (j.val - 108) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow108OK k
  unfold RouteRow108Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow108[j.val - 108]?.getD default)
    (blockIndex 108, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 108 (by decide)] using hk)
theorem RouteRow109Valid (j : Fin 339) (h : 109 ≤ j.val) :
    let route := (RouteRow109[j.val - 109]?).getD default
    gluing (present := flagsPresent) (blockIndex 109, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 109 < 230 := @Nat.sub_lt_sub_right j.val 339 109 h j.isLt
  let k : Fin 230 := ⟨j.val - 109, hj⟩
  have he : 109 + (j.val - 109) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow109OK k
  unfold RouteRow109Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow109[j.val - 109]?.getD default)
    (blockIndex 109, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 109 (by decide)] using hk)
theorem RouteRow110Valid (j : Fin 339) (h : 110 ≤ j.val) :
    let route := (RouteRow110[j.val - 110]?).getD default
    gluing (present := flagsPresent) (blockIndex 110, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 110 < 229 := @Nat.sub_lt_sub_right j.val 339 110 h j.isLt
  let k : Fin 229 := ⟨j.val - 110, hj⟩
  have he : 110 + (j.val - 110) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow110OK k
  unfold RouteRow110Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow110[j.val - 110]?.getD default)
    (blockIndex 110, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 110 (by decide)] using hk)
theorem RouteRow111Valid (j : Fin 339) (h : 111 ≤ j.val) :
    let route := (RouteRow111[j.val - 111]?).getD default
    gluing (present := flagsPresent) (blockIndex 111, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 111 < 228 := @Nat.sub_lt_sub_right j.val 339 111 h j.isLt
  let k : Fin 228 := ⟨j.val - 111, hj⟩
  have he : 111 + (j.val - 111) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow111OK k
  unfold RouteRow111Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow111[j.val - 111]?.getD default)
    (blockIndex 111, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 111 (by decide)] using hk)
theorem RouteRow112Valid (j : Fin 339) (h : 112 ≤ j.val) :
    let route := (RouteRow112[j.val - 112]?).getD default
    gluing (present := flagsPresent) (blockIndex 112, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 112 < 227 := @Nat.sub_lt_sub_right j.val 339 112 h j.isLt
  let k : Fin 227 := ⟨j.val - 112, hj⟩
  have he : 112 + (j.val - 112) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow112OK k
  unfold RouteRow112Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow112[j.val - 112]?.getD default)
    (blockIndex 112, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 112 (by decide)] using hk)
theorem RouteRow113Valid (j : Fin 339) (h : 113 ≤ j.val) :
    let route := (RouteRow113[j.val - 113]?).getD default
    gluing (present := flagsPresent) (blockIndex 113, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 113 < 226 := @Nat.sub_lt_sub_right j.val 339 113 h j.isLt
  let k : Fin 226 := ⟨j.val - 113, hj⟩
  have he : 113 + (j.val - 113) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow113OK k
  unfold RouteRow113Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow113[j.val - 113]?.getD default)
    (blockIndex 113, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 113 (by decide)] using hk)
theorem RouteRow114Valid (j : Fin 339) (h : 114 ≤ j.val) :
    let route := (RouteRow114[j.val - 114]?).getD default
    gluing (present := flagsPresent) (blockIndex 114, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 114 < 225 := @Nat.sub_lt_sub_right j.val 339 114 h j.isLt
  let k : Fin 225 := ⟨j.val - 114, hj⟩
  have he : 114 + (j.val - 114) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow114OK k
  unfold RouteRow114Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow114[j.val - 114]?.getD default)
    (blockIndex 114, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 114 (by decide)] using hk)
theorem RouteRow115Valid (j : Fin 339) (h : 115 ≤ j.val) :
    let route := (RouteRow115[j.val - 115]?).getD default
    gluing (present := flagsPresent) (blockIndex 115, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 115 < 224 := @Nat.sub_lt_sub_right j.val 339 115 h j.isLt
  let k : Fin 224 := ⟨j.val - 115, hj⟩
  have he : 115 + (j.val - 115) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow115OK k
  unfold RouteRow115Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow115[j.val - 115]?.getD default)
    (blockIndex 115, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 115 (by decide)] using hk)
theorem RouteRow116Valid (j : Fin 339) (h : 116 ≤ j.val) :
    let route := (RouteRow116[j.val - 116]?).getD default
    gluing (present := flagsPresent) (blockIndex 116, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 116 < 223 := @Nat.sub_lt_sub_right j.val 339 116 h j.isLt
  let k : Fin 223 := ⟨j.val - 116, hj⟩
  have he : 116 + (j.val - 116) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow116OK k
  unfold RouteRow116Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow116[j.val - 116]?.getD default)
    (blockIndex 116, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 116 (by decide)] using hk)
theorem RouteRow117Valid (j : Fin 339) (h : 117 ≤ j.val) :
    let route := (RouteRow117[j.val - 117]?).getD default
    gluing (present := flagsPresent) (blockIndex 117, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 117 < 222 := @Nat.sub_lt_sub_right j.val 339 117 h j.isLt
  let k : Fin 222 := ⟨j.val - 117, hj⟩
  have he : 117 + (j.val - 117) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow117OK k
  unfold RouteRow117Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow117[j.val - 117]?.getD default)
    (blockIndex 117, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 117 (by decide)] using hk)
theorem RouteRow118Valid (j : Fin 339) (h : 118 ≤ j.val) :
    let route := (RouteRow118[j.val - 118]?).getD default
    gluing (present := flagsPresent) (blockIndex 118, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 118 < 221 := @Nat.sub_lt_sub_right j.val 339 118 h j.isLt
  let k : Fin 221 := ⟨j.val - 118, hj⟩
  have he : 118 + (j.val - 118) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow118OK k
  unfold RouteRow118Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow118[j.val - 118]?.getD default)
    (blockIndex 118, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 118 (by decide)] using hk)
theorem RouteRow119Valid (j : Fin 339) (h : 119 ≤ j.val) :
    let route := (RouteRow119[j.val - 119]?).getD default
    gluing (present := flagsPresent) (blockIndex 119, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 119 < 220 := @Nat.sub_lt_sub_right j.val 339 119 h j.isLt
  let k : Fin 220 := ⟨j.val - 119, hj⟩
  have he : 119 + (j.val - 119) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow119OK k
  unfold RouteRow119Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow119[j.val - 119]?.getD default)
    (blockIndex 119, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 119 (by decide)] using hk)
theorem RouteRow120Valid (j : Fin 339) (h : 120 ≤ j.val) :
    let route := (RouteRow120[j.val - 120]?).getD default
    gluing (present := flagsPresent) (blockIndex 120, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 120 < 219 := @Nat.sub_lt_sub_right j.val 339 120 h j.isLt
  let k : Fin 219 := ⟨j.val - 120, hj⟩
  have he : 120 + (j.val - 120) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow120OK k
  unfold RouteRow120Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow120[j.val - 120]?.getD default)
    (blockIndex 120, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 120 (by decide)] using hk)
theorem RouteRow121Valid (j : Fin 339) (h : 121 ≤ j.val) :
    let route := (RouteRow121[j.val - 121]?).getD default
    gluing (present := flagsPresent) (blockIndex 121, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 121 < 218 := @Nat.sub_lt_sub_right j.val 339 121 h j.isLt
  let k : Fin 218 := ⟨j.val - 121, hj⟩
  have he : 121 + (j.val - 121) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow121OK k
  unfold RouteRow121Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow121[j.val - 121]?.getD default)
    (blockIndex 121, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 121 (by decide)] using hk)
theorem RouteRow122Valid (j : Fin 339) (h : 122 ≤ j.val) :
    let route := (RouteRow122[j.val - 122]?).getD default
    gluing (present := flagsPresent) (blockIndex 122, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 122 < 217 := @Nat.sub_lt_sub_right j.val 339 122 h j.isLt
  let k : Fin 217 := ⟨j.val - 122, hj⟩
  have he : 122 + (j.val - 122) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow122OK k
  unfold RouteRow122Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow122[j.val - 122]?.getD default)
    (blockIndex 122, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 122 (by decide)] using hk)
theorem RouteRow123Valid (j : Fin 339) (h : 123 ≤ j.val) :
    let route := (RouteRow123[j.val - 123]?).getD default
    gluing (present := flagsPresent) (blockIndex 123, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 123 < 216 := @Nat.sub_lt_sub_right j.val 339 123 h j.isLt
  let k : Fin 216 := ⟨j.val - 123, hj⟩
  have he : 123 + (j.val - 123) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow123OK k
  unfold RouteRow123Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow123[j.val - 123]?.getD default)
    (blockIndex 123, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 123 (by decide)] using hk)
theorem RouteRow124Valid (j : Fin 339) (h : 124 ≤ j.val) :
    let route := (RouteRow124[j.val - 124]?).getD default
    gluing (present := flagsPresent) (blockIndex 124, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 124 < 215 := @Nat.sub_lt_sub_right j.val 339 124 h j.isLt
  let k : Fin 215 := ⟨j.val - 124, hj⟩
  have he : 124 + (j.val - 124) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow124OK k
  unfold RouteRow124Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow124[j.val - 124]?.getD default)
    (blockIndex 124, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 124 (by decide)] using hk)
theorem RouteRow125Valid (j : Fin 339) (h : 125 ≤ j.val) :
    let route := (RouteRow125[j.val - 125]?).getD default
    gluing (present := flagsPresent) (blockIndex 125, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 125 < 214 := @Nat.sub_lt_sub_right j.val 339 125 h j.isLt
  let k : Fin 214 := ⟨j.val - 125, hj⟩
  have he : 125 + (j.val - 125) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow125OK k
  unfold RouteRow125Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow125[j.val - 125]?.getD default)
    (blockIndex 125, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 125 (by decide)] using hk)
theorem RouteRow126Valid (j : Fin 339) (h : 126 ≤ j.val) :
    let route := (RouteRow126[j.val - 126]?).getD default
    gluing (present := flagsPresent) (blockIndex 126, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 126 < 213 := @Nat.sub_lt_sub_right j.val 339 126 h j.isLt
  let k : Fin 213 := ⟨j.val - 126, hj⟩
  have he : 126 + (j.val - 126) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow126OK k
  unfold RouteRow126Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow126[j.val - 126]?.getD default)
    (blockIndex 126, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 126 (by decide)] using hk)
theorem RouteRow127Valid (j : Fin 339) (h : 127 ≤ j.val) :
    let route := (RouteRow127[j.val - 127]?).getD default
    gluing (present := flagsPresent) (blockIndex 127, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 127 < 212 := @Nat.sub_lt_sub_right j.val 339 127 h j.isLt
  let k : Fin 212 := ⟨j.val - 127, hj⟩
  have he : 127 + (j.val - 127) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow127OK k
  unfold RouteRow127Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow127[j.val - 127]?.getD default)
    (blockIndex 127, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 127 (by decide)] using hk)
theorem RouteRow128Valid (j : Fin 339) (h : 128 ≤ j.val) :
    let route := (RouteRow128[j.val - 128]?).getD default
    gluing (present := flagsPresent) (blockIndex 128, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 128 < 211 := @Nat.sub_lt_sub_right j.val 339 128 h j.isLt
  let k : Fin 211 := ⟨j.val - 128, hj⟩
  have he : 128 + (j.val - 128) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow128OK k
  unfold RouteRow128Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow128[j.val - 128]?.getD default)
    (blockIndex 128, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 128 (by decide)] using hk)
theorem RouteRow129Valid (j : Fin 339) (h : 129 ≤ j.val) :
    let route := (RouteRow129[j.val - 129]?).getD default
    gluing (present := flagsPresent) (blockIndex 129, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 129 < 210 := @Nat.sub_lt_sub_right j.val 339 129 h j.isLt
  let k : Fin 210 := ⟨j.val - 129, hj⟩
  have he : 129 + (j.val - 129) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow129OK k
  unfold RouteRow129Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow129[j.val - 129]?.getD default)
    (blockIndex 129, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 129 (by decide)] using hk)
theorem RouteRow130Valid (j : Fin 339) (h : 130 ≤ j.val) :
    let route := (RouteRow130[j.val - 130]?).getD default
    gluing (present := flagsPresent) (blockIndex 130, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 130 < 209 := @Nat.sub_lt_sub_right j.val 339 130 h j.isLt
  let k : Fin 209 := ⟨j.val - 130, hj⟩
  have he : 130 + (j.val - 130) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow130OK k
  unfold RouteRow130Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow130[j.val - 130]?.getD default)
    (blockIndex 130, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 130 (by decide)] using hk)
theorem RouteRow131Valid (j : Fin 339) (h : 131 ≤ j.val) :
    let route := (RouteRow131[j.val - 131]?).getD default
    gluing (present := flagsPresent) (blockIndex 131, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 131 < 208 := @Nat.sub_lt_sub_right j.val 339 131 h j.isLt
  let k : Fin 208 := ⟨j.val - 131, hj⟩
  have he : 131 + (j.val - 131) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow131OK k
  unfold RouteRow131Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow131[j.val - 131]?.getD default)
    (blockIndex 131, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 131 (by decide)] using hk)
theorem RouteRow132Valid (j : Fin 339) (h : 132 ≤ j.val) :
    let route := (RouteRow132[j.val - 132]?).getD default
    gluing (present := flagsPresent) (blockIndex 132, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 132 < 207 := @Nat.sub_lt_sub_right j.val 339 132 h j.isLt
  let k : Fin 207 := ⟨j.val - 132, hj⟩
  have he : 132 + (j.val - 132) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow132OK k
  unfold RouteRow132Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow132[j.val - 132]?.getD default)
    (blockIndex 132, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 132 (by decide)] using hk)
theorem RouteRow133Valid (j : Fin 339) (h : 133 ≤ j.val) :
    let route := (RouteRow133[j.val - 133]?).getD default
    gluing (present := flagsPresent) (blockIndex 133, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 133 < 206 := @Nat.sub_lt_sub_right j.val 339 133 h j.isLt
  let k : Fin 206 := ⟨j.val - 133, hj⟩
  have he : 133 + (j.val - 133) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow133OK k
  unfold RouteRow133Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow133[j.val - 133]?.getD default)
    (blockIndex 133, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 133 (by decide)] using hk)
theorem RouteRow134Valid (j : Fin 339) (h : 134 ≤ j.val) :
    let route := (RouteRow134[j.val - 134]?).getD default
    gluing (present := flagsPresent) (blockIndex 134, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 134 < 205 := @Nat.sub_lt_sub_right j.val 339 134 h j.isLt
  let k : Fin 205 := ⟨j.val - 134, hj⟩
  have he : 134 + (j.val - 134) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow134OK k
  unfold RouteRow134Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow134[j.val - 134]?.getD default)
    (blockIndex 134, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 134 (by decide)] using hk)
theorem RouteRow135Valid (j : Fin 339) (h : 135 ≤ j.val) :
    let route := (RouteRow135[j.val - 135]?).getD default
    gluing (present := flagsPresent) (blockIndex 135, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 135 < 204 := @Nat.sub_lt_sub_right j.val 339 135 h j.isLt
  let k : Fin 204 := ⟨j.val - 135, hj⟩
  have he : 135 + (j.val - 135) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow135OK k
  unfold RouteRow135Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow135[j.val - 135]?.getD default)
    (blockIndex 135, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 135 (by decide)] using hk)
theorem RouteRow136Valid (j : Fin 339) (h : 136 ≤ j.val) :
    let route := (RouteRow136[j.val - 136]?).getD default
    gluing (present := flagsPresent) (blockIndex 136, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 136 < 203 := @Nat.sub_lt_sub_right j.val 339 136 h j.isLt
  let k : Fin 203 := ⟨j.val - 136, hj⟩
  have he : 136 + (j.val - 136) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow136OK k
  unfold RouteRow136Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow136[j.val - 136]?.getD default)
    (blockIndex 136, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 136 (by decide)] using hk)
theorem RouteRow137Valid (j : Fin 339) (h : 137 ≤ j.val) :
    let route := (RouteRow137[j.val - 137]?).getD default
    gluing (present := flagsPresent) (blockIndex 137, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 137 < 202 := @Nat.sub_lt_sub_right j.val 339 137 h j.isLt
  let k : Fin 202 := ⟨j.val - 137, hj⟩
  have he : 137 + (j.val - 137) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow137OK k
  unfold RouteRow137Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow137[j.val - 137]?.getD default)
    (blockIndex 137, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 137 (by decide)] using hk)
theorem RouteRow138Valid (j : Fin 339) (h : 138 ≤ j.val) :
    let route := (RouteRow138[j.val - 138]?).getD default
    gluing (present := flagsPresent) (blockIndex 138, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 138 < 201 := @Nat.sub_lt_sub_right j.val 339 138 h j.isLt
  let k : Fin 201 := ⟨j.val - 138, hj⟩
  have he : 138 + (j.val - 138) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow138OK k
  unfold RouteRow138Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow138[j.val - 138]?.getD default)
    (blockIndex 138, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 138 (by decide)] using hk)
theorem RouteRow139Valid (j : Fin 339) (h : 139 ≤ j.val) :
    let route := (RouteRow139[j.val - 139]?).getD default
    gluing (present := flagsPresent) (blockIndex 139, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 139 < 200 := @Nat.sub_lt_sub_right j.val 339 139 h j.isLt
  let k : Fin 200 := ⟨j.val - 139, hj⟩
  have he : 139 + (j.val - 139) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow139OK k
  unfold RouteRow139Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow139[j.val - 139]?.getD default)
    (blockIndex 139, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 139 (by decide)] using hk)
theorem RouteRow140Valid (j : Fin 339) (h : 140 ≤ j.val) :
    let route := (RouteRow140[j.val - 140]?).getD default
    gluing (present := flagsPresent) (blockIndex 140, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 140 < 199 := @Nat.sub_lt_sub_right j.val 339 140 h j.isLt
  let k : Fin 199 := ⟨j.val - 140, hj⟩
  have he : 140 + (j.val - 140) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow140OK k
  unfold RouteRow140Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow140[j.val - 140]?.getD default)
    (blockIndex 140, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 140 (by decide)] using hk)
theorem RouteRow141Valid (j : Fin 339) (h : 141 ≤ j.val) :
    let route := (RouteRow141[j.val - 141]?).getD default
    gluing (present := flagsPresent) (blockIndex 141, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 141 < 198 := @Nat.sub_lt_sub_right j.val 339 141 h j.isLt
  let k : Fin 198 := ⟨j.val - 141, hj⟩
  have he : 141 + (j.val - 141) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow141OK k
  unfold RouteRow141Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow141[j.val - 141]?.getD default)
    (blockIndex 141, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 141 (by decide)] using hk)
theorem RouteRow142Valid (j : Fin 339) (h : 142 ≤ j.val) :
    let route := (RouteRow142[j.val - 142]?).getD default
    gluing (present := flagsPresent) (blockIndex 142, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 142 < 197 := @Nat.sub_lt_sub_right j.val 339 142 h j.isLt
  let k : Fin 197 := ⟨j.val - 142, hj⟩
  have he : 142 + (j.val - 142) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow142OK k
  unfold RouteRow142Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow142[j.val - 142]?.getD default)
    (blockIndex 142, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 142 (by decide)] using hk)
theorem RouteRow143Valid (j : Fin 339) (h : 143 ≤ j.val) :
    let route := (RouteRow143[j.val - 143]?).getD default
    gluing (present := flagsPresent) (blockIndex 143, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 143 < 196 := @Nat.sub_lt_sub_right j.val 339 143 h j.isLt
  let k : Fin 196 := ⟨j.val - 143, hj⟩
  have he : 143 + (j.val - 143) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow143OK k
  unfold RouteRow143Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow143[j.val - 143]?.getD default)
    (blockIndex 143, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 143 (by decide)] using hk)
theorem RouteRow144Valid (j : Fin 339) (h : 144 ≤ j.val) :
    let route := (RouteRow144[j.val - 144]?).getD default
    gluing (present := flagsPresent) (blockIndex 144, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 144 < 195 := @Nat.sub_lt_sub_right j.val 339 144 h j.isLt
  let k : Fin 195 := ⟨j.val - 144, hj⟩
  have he : 144 + (j.val - 144) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow144OK k
  unfold RouteRow144Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow144[j.val - 144]?.getD default)
    (blockIndex 144, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 144 (by decide)] using hk)
theorem RouteRow145Valid (j : Fin 339) (h : 145 ≤ j.val) :
    let route := (RouteRow145[j.val - 145]?).getD default
    gluing (present := flagsPresent) (blockIndex 145, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 145 < 194 := @Nat.sub_lt_sub_right j.val 339 145 h j.isLt
  let k : Fin 194 := ⟨j.val - 145, hj⟩
  have he : 145 + (j.val - 145) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow145OK k
  unfold RouteRow145Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow145[j.val - 145]?.getD default)
    (blockIndex 145, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 145 (by decide)] using hk)
theorem RouteRow146Valid (j : Fin 339) (h : 146 ≤ j.val) :
    let route := (RouteRow146[j.val - 146]?).getD default
    gluing (present := flagsPresent) (blockIndex 146, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 146 < 193 := @Nat.sub_lt_sub_right j.val 339 146 h j.isLt
  let k : Fin 193 := ⟨j.val - 146, hj⟩
  have he : 146 + (j.val - 146) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow146OK k
  unfold RouteRow146Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow146[j.val - 146]?.getD default)
    (blockIndex 146, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 146 (by decide)] using hk)
theorem RouteRow147Valid (j : Fin 339) (h : 147 ≤ j.val) :
    let route := (RouteRow147[j.val - 147]?).getD default
    gluing (present := flagsPresent) (blockIndex 147, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 147 < 192 := @Nat.sub_lt_sub_right j.val 339 147 h j.isLt
  let k : Fin 192 := ⟨j.val - 147, hj⟩
  have he : 147 + (j.val - 147) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow147OK k
  unfold RouteRow147Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow147[j.val - 147]?.getD default)
    (blockIndex 147, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 147 (by decide)] using hk)
theorem RouteRow148Valid (j : Fin 339) (h : 148 ≤ j.val) :
    let route := (RouteRow148[j.val - 148]?).getD default
    gluing (present := flagsPresent) (blockIndex 148, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 148 < 191 := @Nat.sub_lt_sub_right j.val 339 148 h j.isLt
  let k : Fin 191 := ⟨j.val - 148, hj⟩
  have he : 148 + (j.val - 148) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow148OK k
  unfold RouteRow148Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow148[j.val - 148]?.getD default)
    (blockIndex 148, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 148 (by decide)] using hk)
theorem RouteRow149Valid (j : Fin 339) (h : 149 ≤ j.val) :
    let route := (RouteRow149[j.val - 149]?).getD default
    gluing (present := flagsPresent) (blockIndex 149, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 149 < 190 := @Nat.sub_lt_sub_right j.val 339 149 h j.isLt
  let k : Fin 190 := ⟨j.val - 149, hj⟩
  have he : 149 + (j.val - 149) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow149OK k
  unfold RouteRow149Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow149[j.val - 149]?.getD default)
    (blockIndex 149, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 149 (by decide)] using hk)
theorem RouteRow150Valid (j : Fin 339) (h : 150 ≤ j.val) :
    let route := (RouteRow150[j.val - 150]?).getD default
    gluing (present := flagsPresent) (blockIndex 150, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 150 < 189 := @Nat.sub_lt_sub_right j.val 339 150 h j.isLt
  let k : Fin 189 := ⟨j.val - 150, hj⟩
  have he : 150 + (j.val - 150) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow150OK k
  unfold RouteRow150Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow150[j.val - 150]?.getD default)
    (blockIndex 150, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 150 (by decide)] using hk)
theorem RouteRow151Valid (j : Fin 339) (h : 151 ≤ j.val) :
    let route := (RouteRow151[j.val - 151]?).getD default
    gluing (present := flagsPresent) (blockIndex 151, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 151 < 188 := @Nat.sub_lt_sub_right j.val 339 151 h j.isLt
  let k : Fin 188 := ⟨j.val - 151, hj⟩
  have he : 151 + (j.val - 151) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow151OK k
  unfold RouteRow151Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow151[j.val - 151]?.getD default)
    (blockIndex 151, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 151 (by decide)] using hk)
theorem RouteRow152Valid (j : Fin 339) (h : 152 ≤ j.val) :
    let route := (RouteRow152[j.val - 152]?).getD default
    gluing (present := flagsPresent) (blockIndex 152, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 152 < 187 := @Nat.sub_lt_sub_right j.val 339 152 h j.isLt
  let k : Fin 187 := ⟨j.val - 152, hj⟩
  have he : 152 + (j.val - 152) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow152OK k
  unfold RouteRow152Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow152[j.val - 152]?.getD default)
    (blockIndex 152, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 152 (by decide)] using hk)
theorem RouteRow153Valid (j : Fin 339) (h : 153 ≤ j.val) :
    let route := (RouteRow153[j.val - 153]?).getD default
    gluing (present := flagsPresent) (blockIndex 153, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 153 < 186 := @Nat.sub_lt_sub_right j.val 339 153 h j.isLt
  let k : Fin 186 := ⟨j.val - 153, hj⟩
  have he : 153 + (j.val - 153) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow153OK k
  unfold RouteRow153Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow153[j.val - 153]?.getD default)
    (blockIndex 153, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 153 (by decide)] using hk)
theorem RouteRow154Valid (j : Fin 339) (h : 154 ≤ j.val) :
    let route := (RouteRow154[j.val - 154]?).getD default
    gluing (present := flagsPresent) (blockIndex 154, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 154 < 185 := @Nat.sub_lt_sub_right j.val 339 154 h j.isLt
  let k : Fin 185 := ⟨j.val - 154, hj⟩
  have he : 154 + (j.val - 154) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow154OK k
  unfold RouteRow154Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow154[j.val - 154]?.getD default)
    (blockIndex 154, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 154 (by decide)] using hk)
theorem RouteRow155Valid (j : Fin 339) (h : 155 ≤ j.val) :
    let route := (RouteRow155[j.val - 155]?).getD default
    gluing (present := flagsPresent) (blockIndex 155, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 155 < 184 := @Nat.sub_lt_sub_right j.val 339 155 h j.isLt
  let k : Fin 184 := ⟨j.val - 155, hj⟩
  have he : 155 + (j.val - 155) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow155OK k
  unfold RouteRow155Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow155[j.val - 155]?.getD default)
    (blockIndex 155, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 155 (by decide)] using hk)
theorem RouteRow156Valid (j : Fin 339) (h : 156 ≤ j.val) :
    let route := (RouteRow156[j.val - 156]?).getD default
    gluing (present := flagsPresent) (blockIndex 156, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 156 < 183 := @Nat.sub_lt_sub_right j.val 339 156 h j.isLt
  let k : Fin 183 := ⟨j.val - 156, hj⟩
  have he : 156 + (j.val - 156) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow156OK k
  unfold RouteRow156Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow156[j.val - 156]?.getD default)
    (blockIndex 156, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 156 (by decide)] using hk)
theorem RouteRow157Valid (j : Fin 339) (h : 157 ≤ j.val) :
    let route := (RouteRow157[j.val - 157]?).getD default
    gluing (present := flagsPresent) (blockIndex 157, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 157 < 182 := @Nat.sub_lt_sub_right j.val 339 157 h j.isLt
  let k : Fin 182 := ⟨j.val - 157, hj⟩
  have he : 157 + (j.val - 157) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow157OK k
  unfold RouteRow157Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow157[j.val - 157]?.getD default)
    (blockIndex 157, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 157 (by decide)] using hk)
theorem RouteRow158Valid (j : Fin 339) (h : 158 ≤ j.val) :
    let route := (RouteRow158[j.val - 158]?).getD default
    gluing (present := flagsPresent) (blockIndex 158, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 158 < 181 := @Nat.sub_lt_sub_right j.val 339 158 h j.isLt
  let k : Fin 181 := ⟨j.val - 158, hj⟩
  have he : 158 + (j.val - 158) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow158OK k
  unfold RouteRow158Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow158[j.val - 158]?.getD default)
    (blockIndex 158, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 158 (by decide)] using hk)
theorem RouteRow159Valid (j : Fin 339) (h : 159 ≤ j.val) :
    let route := (RouteRow159[j.val - 159]?).getD default
    gluing (present := flagsPresent) (blockIndex 159, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 159 < 180 := @Nat.sub_lt_sub_right j.val 339 159 h j.isLt
  let k : Fin 180 := ⟨j.val - 159, hj⟩
  have he : 159 + (j.val - 159) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow159OK k
  unfold RouteRow159Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow159[j.val - 159]?.getD default)
    (blockIndex 159, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 159 (by decide)] using hk)
theorem RouteRow160Valid (j : Fin 339) (h : 160 ≤ j.val) :
    let route := (RouteRow160[j.val - 160]?).getD default
    gluing (present := flagsPresent) (blockIndex 160, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 160 < 179 := @Nat.sub_lt_sub_right j.val 339 160 h j.isLt
  let k : Fin 179 := ⟨j.val - 160, hj⟩
  have he : 160 + (j.val - 160) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow160OK k
  unfold RouteRow160Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow160[j.val - 160]?.getD default)
    (blockIndex 160, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 160 (by decide)] using hk)
theorem RouteRow161Valid (j : Fin 339) (h : 161 ≤ j.val) :
    let route := (RouteRow161[j.val - 161]?).getD default
    gluing (present := flagsPresent) (blockIndex 161, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 161 < 178 := @Nat.sub_lt_sub_right j.val 339 161 h j.isLt
  let k : Fin 178 := ⟨j.val - 161, hj⟩
  have he : 161 + (j.val - 161) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow161OK k
  unfold RouteRow161Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow161[j.val - 161]?.getD default)
    (blockIndex 161, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 161 (by decide)] using hk)
theorem RouteRow162Valid (j : Fin 339) (h : 162 ≤ j.val) :
    let route := (RouteRow162[j.val - 162]?).getD default
    gluing (present := flagsPresent) (blockIndex 162, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 162 < 177 := @Nat.sub_lt_sub_right j.val 339 162 h j.isLt
  let k : Fin 177 := ⟨j.val - 162, hj⟩
  have he : 162 + (j.val - 162) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow162OK k
  unfold RouteRow162Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow162[j.val - 162]?.getD default)
    (blockIndex 162, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 162 (by decide)] using hk)
theorem RouteRow163Valid (j : Fin 339) (h : 163 ≤ j.val) :
    let route := (RouteRow163[j.val - 163]?).getD default
    gluing (present := flagsPresent) (blockIndex 163, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 163 < 176 := @Nat.sub_lt_sub_right j.val 339 163 h j.isLt
  let k : Fin 176 := ⟨j.val - 163, hj⟩
  have he : 163 + (j.val - 163) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow163OK k
  unfold RouteRow163Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow163[j.val - 163]?.getD default)
    (blockIndex 163, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 163 (by decide)] using hk)
theorem RouteRow164Valid (j : Fin 339) (h : 164 ≤ j.val) :
    let route := (RouteRow164[j.val - 164]?).getD default
    gluing (present := flagsPresent) (blockIndex 164, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 164 < 175 := @Nat.sub_lt_sub_right j.val 339 164 h j.isLt
  let k : Fin 175 := ⟨j.val - 164, hj⟩
  have he : 164 + (j.val - 164) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow164OK k
  unfold RouteRow164Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow164[j.val - 164]?.getD default)
    (blockIndex 164, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 164 (by decide)] using hk)
theorem RouteRow165Valid (j : Fin 339) (h : 165 ≤ j.val) :
    let route := (RouteRow165[j.val - 165]?).getD default
    gluing (present := flagsPresent) (blockIndex 165, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 165 < 174 := @Nat.sub_lt_sub_right j.val 339 165 h j.isLt
  let k : Fin 174 := ⟨j.val - 165, hj⟩
  have he : 165 + (j.val - 165) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow165OK k
  unfold RouteRow165Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow165[j.val - 165]?.getD default)
    (blockIndex 165, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 165 (by decide)] using hk)
theorem RouteRow166Valid (j : Fin 339) (h : 166 ≤ j.val) :
    let route := (RouteRow166[j.val - 166]?).getD default
    gluing (present := flagsPresent) (blockIndex 166, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 166 < 173 := @Nat.sub_lt_sub_right j.val 339 166 h j.isLt
  let k : Fin 173 := ⟨j.val - 166, hj⟩
  have he : 166 + (j.val - 166) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow166OK k
  unfold RouteRow166Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow166[j.val - 166]?.getD default)
    (blockIndex 166, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 166 (by decide)] using hk)
theorem RouteRow167Valid (j : Fin 339) (h : 167 ≤ j.val) :
    let route := (RouteRow167[j.val - 167]?).getD default
    gluing (present := flagsPresent) (blockIndex 167, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 167 < 172 := @Nat.sub_lt_sub_right j.val 339 167 h j.isLt
  let k : Fin 172 := ⟨j.val - 167, hj⟩
  have he : 167 + (j.val - 167) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow167OK k
  unfold RouteRow167Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow167[j.val - 167]?.getD default)
    (blockIndex 167, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 167 (by decide)] using hk)
theorem RouteRow168Valid (j : Fin 339) (h : 168 ≤ j.val) :
    let route := (RouteRow168[j.val - 168]?).getD default
    gluing (present := flagsPresent) (blockIndex 168, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 168 < 171 := @Nat.sub_lt_sub_right j.val 339 168 h j.isLt
  let k : Fin 171 := ⟨j.val - 168, hj⟩
  have he : 168 + (j.val - 168) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow168OK k
  unfold RouteRow168Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow168[j.val - 168]?.getD default)
    (blockIndex 168, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 168 (by decide)] using hk)
theorem RouteRow169Valid (j : Fin 339) (h : 169 ≤ j.val) :
    let route := (RouteRow169[j.val - 169]?).getD default
    gluing (present := flagsPresent) (blockIndex 169, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 169 < 170 := @Nat.sub_lt_sub_right j.val 339 169 h j.isLt
  let k : Fin 170 := ⟨j.val - 169, hj⟩
  have he : 169 + (j.val - 169) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow169OK k
  unfold RouteRow169Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow169[j.val - 169]?.getD default)
    (blockIndex 169, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 169 (by decide)] using hk)
theorem RouteRow170Valid (j : Fin 339) (h : 170 ≤ j.val) :
    let route := (RouteRow170[j.val - 170]?).getD default
    gluing (present := flagsPresent) (blockIndex 170, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 170 < 169 := @Nat.sub_lt_sub_right j.val 339 170 h j.isLt
  let k : Fin 169 := ⟨j.val - 170, hj⟩
  have he : 170 + (j.val - 170) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow170OK k
  unfold RouteRow170Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow170[j.val - 170]?.getD default)
    (blockIndex 170, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 170 (by decide)] using hk)
theorem RouteRow171Valid (j : Fin 339) (h : 171 ≤ j.val) :
    let route := (RouteRow171[j.val - 171]?).getD default
    gluing (present := flagsPresent) (blockIndex 171, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 171 < 168 := @Nat.sub_lt_sub_right j.val 339 171 h j.isLt
  let k : Fin 168 := ⟨j.val - 171, hj⟩
  have he : 171 + (j.val - 171) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow171OK k
  unfold RouteRow171Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow171[j.val - 171]?.getD default)
    (blockIndex 171, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 171 (by decide)] using hk)
theorem RouteRow172Valid (j : Fin 339) (h : 172 ≤ j.val) :
    let route := (RouteRow172[j.val - 172]?).getD default
    gluing (present := flagsPresent) (blockIndex 172, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 172 < 167 := @Nat.sub_lt_sub_right j.val 339 172 h j.isLt
  let k : Fin 167 := ⟨j.val - 172, hj⟩
  have he : 172 + (j.val - 172) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow172OK k
  unfold RouteRow172Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow172[j.val - 172]?.getD default)
    (blockIndex 172, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 172 (by decide)] using hk)
theorem RouteRow173Valid (j : Fin 339) (h : 173 ≤ j.val) :
    let route := (RouteRow173[j.val - 173]?).getD default
    gluing (present := flagsPresent) (blockIndex 173, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 173 < 166 := @Nat.sub_lt_sub_right j.val 339 173 h j.isLt
  let k : Fin 166 := ⟨j.val - 173, hj⟩
  have he : 173 + (j.val - 173) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow173OK k
  unfold RouteRow173Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow173[j.val - 173]?.getD default)
    (blockIndex 173, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 173 (by decide)] using hk)
theorem RouteRow174Valid (j : Fin 339) (h : 174 ≤ j.val) :
    let route := (RouteRow174[j.val - 174]?).getD default
    gluing (present := flagsPresent) (blockIndex 174, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 174 < 165 := @Nat.sub_lt_sub_right j.val 339 174 h j.isLt
  let k : Fin 165 := ⟨j.val - 174, hj⟩
  have he : 174 + (j.val - 174) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow174OK k
  unfold RouteRow174Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow174[j.val - 174]?.getD default)
    (blockIndex 174, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 174 (by decide)] using hk)
theorem RouteRow175Valid (j : Fin 339) (h : 175 ≤ j.val) :
    let route := (RouteRow175[j.val - 175]?).getD default
    gluing (present := flagsPresent) (blockIndex 175, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 175 < 164 := @Nat.sub_lt_sub_right j.val 339 175 h j.isLt
  let k : Fin 164 := ⟨j.val - 175, hj⟩
  have he : 175 + (j.val - 175) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow175OK k
  unfold RouteRow175Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow175[j.val - 175]?.getD default)
    (blockIndex 175, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 175 (by decide)] using hk)
theorem RouteRow176Valid (j : Fin 339) (h : 176 ≤ j.val) :
    let route := (RouteRow176[j.val - 176]?).getD default
    gluing (present := flagsPresent) (blockIndex 176, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 176 < 163 := @Nat.sub_lt_sub_right j.val 339 176 h j.isLt
  let k : Fin 163 := ⟨j.val - 176, hj⟩
  have he : 176 + (j.val - 176) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow176OK k
  unfold RouteRow176Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow176[j.val - 176]?.getD default)
    (blockIndex 176, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 176 (by decide)] using hk)
theorem RouteRow177Valid (j : Fin 339) (h : 177 ≤ j.val) :
    let route := (RouteRow177[j.val - 177]?).getD default
    gluing (present := flagsPresent) (blockIndex 177, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 177 < 162 := @Nat.sub_lt_sub_right j.val 339 177 h j.isLt
  let k : Fin 162 := ⟨j.val - 177, hj⟩
  have he : 177 + (j.val - 177) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow177OK k
  unfold RouteRow177Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow177[j.val - 177]?.getD default)
    (blockIndex 177, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 177 (by decide)] using hk)
theorem RouteRow178Valid (j : Fin 339) (h : 178 ≤ j.val) :
    let route := (RouteRow178[j.val - 178]?).getD default
    gluing (present := flagsPresent) (blockIndex 178, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 178 < 161 := @Nat.sub_lt_sub_right j.val 339 178 h j.isLt
  let k : Fin 161 := ⟨j.val - 178, hj⟩
  have he : 178 + (j.val - 178) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow178OK k
  unfold RouteRow178Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow178[j.val - 178]?.getD default)
    (blockIndex 178, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 178 (by decide)] using hk)
theorem RouteRow179Valid (j : Fin 339) (h : 179 ≤ j.val) :
    let route := (RouteRow179[j.val - 179]?).getD default
    gluing (present := flagsPresent) (blockIndex 179, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 179 < 160 := @Nat.sub_lt_sub_right j.val 339 179 h j.isLt
  let k : Fin 160 := ⟨j.val - 179, hj⟩
  have he : 179 + (j.val - 179) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow179OK k
  unfold RouteRow179Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow179[j.val - 179]?.getD default)
    (blockIndex 179, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 179 (by decide)] using hk)
theorem RouteRow180Valid (j : Fin 339) (h : 180 ≤ j.val) :
    let route := (RouteRow180[j.val - 180]?).getD default
    gluing (present := flagsPresent) (blockIndex 180, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 180 < 159 := @Nat.sub_lt_sub_right j.val 339 180 h j.isLt
  let k : Fin 159 := ⟨j.val - 180, hj⟩
  have he : 180 + (j.val - 180) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow180OK k
  unfold RouteRow180Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow180[j.val - 180]?.getD default)
    (blockIndex 180, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 180 (by decide)] using hk)
theorem RouteRow181Valid (j : Fin 339) (h : 181 ≤ j.val) :
    let route := (RouteRow181[j.val - 181]?).getD default
    gluing (present := flagsPresent) (blockIndex 181, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 181 < 158 := @Nat.sub_lt_sub_right j.val 339 181 h j.isLt
  let k : Fin 158 := ⟨j.val - 181, hj⟩
  have he : 181 + (j.val - 181) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow181OK k
  unfold RouteRow181Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow181[j.val - 181]?.getD default)
    (blockIndex 181, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 181 (by decide)] using hk)
theorem RouteRow182Valid (j : Fin 339) (h : 182 ≤ j.val) :
    let route := (RouteRow182[j.val - 182]?).getD default
    gluing (present := flagsPresent) (blockIndex 182, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 182 < 157 := @Nat.sub_lt_sub_right j.val 339 182 h j.isLt
  let k : Fin 157 := ⟨j.val - 182, hj⟩
  have he : 182 + (j.val - 182) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow182OK k
  unfold RouteRow182Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow182[j.val - 182]?.getD default)
    (blockIndex 182, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 182 (by decide)] using hk)
theorem RouteRow183Valid (j : Fin 339) (h : 183 ≤ j.val) :
    let route := (RouteRow183[j.val - 183]?).getD default
    gluing (present := flagsPresent) (blockIndex 183, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 183 < 156 := @Nat.sub_lt_sub_right j.val 339 183 h j.isLt
  let k : Fin 156 := ⟨j.val - 183, hj⟩
  have he : 183 + (j.val - 183) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow183OK k
  unfold RouteRow183Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow183[j.val - 183]?.getD default)
    (blockIndex 183, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 183 (by decide)] using hk)
theorem RouteRow184Valid (j : Fin 339) (h : 184 ≤ j.val) :
    let route := (RouteRow184[j.val - 184]?).getD default
    gluing (present := flagsPresent) (blockIndex 184, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 184 < 155 := @Nat.sub_lt_sub_right j.val 339 184 h j.isLt
  let k : Fin 155 := ⟨j.val - 184, hj⟩
  have he : 184 + (j.val - 184) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow184OK k
  unfold RouteRow184Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow184[j.val - 184]?.getD default)
    (blockIndex 184, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 184 (by decide)] using hk)
theorem RouteRow185Valid (j : Fin 339) (h : 185 ≤ j.val) :
    let route := (RouteRow185[j.val - 185]?).getD default
    gluing (present := flagsPresent) (blockIndex 185, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 185 < 154 := @Nat.sub_lt_sub_right j.val 339 185 h j.isLt
  let k : Fin 154 := ⟨j.val - 185, hj⟩
  have he : 185 + (j.val - 185) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow185OK k
  unfold RouteRow185Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow185[j.val - 185]?.getD default)
    (blockIndex 185, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 185 (by decide)] using hk)
theorem RouteRow186Valid (j : Fin 339) (h : 186 ≤ j.val) :
    let route := (RouteRow186[j.val - 186]?).getD default
    gluing (present := flagsPresent) (blockIndex 186, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 186 < 153 := @Nat.sub_lt_sub_right j.val 339 186 h j.isLt
  let k : Fin 153 := ⟨j.val - 186, hj⟩
  have he : 186 + (j.val - 186) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow186OK k
  unfold RouteRow186Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow186[j.val - 186]?.getD default)
    (blockIndex 186, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 186 (by decide)] using hk)
theorem RouteRow187Valid (j : Fin 339) (h : 187 ≤ j.val) :
    let route := (RouteRow187[j.val - 187]?).getD default
    gluing (present := flagsPresent) (blockIndex 187, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 187 < 152 := @Nat.sub_lt_sub_right j.val 339 187 h j.isLt
  let k : Fin 152 := ⟨j.val - 187, hj⟩
  have he : 187 + (j.val - 187) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow187OK k
  unfold RouteRow187Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow187[j.val - 187]?.getD default)
    (blockIndex 187, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 187 (by decide)] using hk)
theorem RouteRow188Valid (j : Fin 339) (h : 188 ≤ j.val) :
    let route := (RouteRow188[j.val - 188]?).getD default
    gluing (present := flagsPresent) (blockIndex 188, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 188 < 151 := @Nat.sub_lt_sub_right j.val 339 188 h j.isLt
  let k : Fin 151 := ⟨j.val - 188, hj⟩
  have he : 188 + (j.val - 188) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow188OK k
  unfold RouteRow188Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow188[j.val - 188]?.getD default)
    (blockIndex 188, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 188 (by decide)] using hk)
theorem RouteRow189Valid (j : Fin 339) (h : 189 ≤ j.val) :
    let route := (RouteRow189[j.val - 189]?).getD default
    gluing (present := flagsPresent) (blockIndex 189, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 189 < 150 := @Nat.sub_lt_sub_right j.val 339 189 h j.isLt
  let k : Fin 150 := ⟨j.val - 189, hj⟩
  have he : 189 + (j.val - 189) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow189OK k
  unfold RouteRow189Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow189[j.val - 189]?.getD default)
    (blockIndex 189, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 189 (by decide)] using hk)
theorem RouteRow190Valid (j : Fin 339) (h : 190 ≤ j.val) :
    let route := (RouteRow190[j.val - 190]?).getD default
    gluing (present := flagsPresent) (blockIndex 190, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 190 < 149 := @Nat.sub_lt_sub_right j.val 339 190 h j.isLt
  let k : Fin 149 := ⟨j.val - 190, hj⟩
  have he : 190 + (j.val - 190) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow190OK k
  unfold RouteRow190Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow190[j.val - 190]?.getD default)
    (blockIndex 190, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 190 (by decide)] using hk)
theorem RouteRow191Valid (j : Fin 339) (h : 191 ≤ j.val) :
    let route := (RouteRow191[j.val - 191]?).getD default
    gluing (present := flagsPresent) (blockIndex 191, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 191 < 148 := @Nat.sub_lt_sub_right j.val 339 191 h j.isLt
  let k : Fin 148 := ⟨j.val - 191, hj⟩
  have he : 191 + (j.val - 191) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow191OK k
  unfold RouteRow191Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow191[j.val - 191]?.getD default)
    (blockIndex 191, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 191 (by decide)] using hk)
theorem RouteRow192Valid (j : Fin 339) (h : 192 ≤ j.val) :
    let route := (RouteRow192[j.val - 192]?).getD default
    gluing (present := flagsPresent) (blockIndex 192, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 192 < 147 := @Nat.sub_lt_sub_right j.val 339 192 h j.isLt
  let k : Fin 147 := ⟨j.val - 192, hj⟩
  have he : 192 + (j.val - 192) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow192OK k
  unfold RouteRow192Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow192[j.val - 192]?.getD default)
    (blockIndex 192, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 192 (by decide)] using hk)
theorem RouteRow193Valid (j : Fin 339) (h : 193 ≤ j.val) :
    let route := (RouteRow193[j.val - 193]?).getD default
    gluing (present := flagsPresent) (blockIndex 193, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 193 < 146 := @Nat.sub_lt_sub_right j.val 339 193 h j.isLt
  let k : Fin 146 := ⟨j.val - 193, hj⟩
  have he : 193 + (j.val - 193) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow193OK k
  unfold RouteRow193Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow193[j.val - 193]?.getD default)
    (blockIndex 193, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 193 (by decide)] using hk)
theorem RouteRow194Valid (j : Fin 339) (h : 194 ≤ j.val) :
    let route := (RouteRow194[j.val - 194]?).getD default
    gluing (present := flagsPresent) (blockIndex 194, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 194 < 145 := @Nat.sub_lt_sub_right j.val 339 194 h j.isLt
  let k : Fin 145 := ⟨j.val - 194, hj⟩
  have he : 194 + (j.val - 194) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow194OK k
  unfold RouteRow194Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow194[j.val - 194]?.getD default)
    (blockIndex 194, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 194 (by decide)] using hk)
theorem RouteRow195Valid (j : Fin 339) (h : 195 ≤ j.val) :
    let route := (RouteRow195[j.val - 195]?).getD default
    gluing (present := flagsPresent) (blockIndex 195, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 195 < 144 := @Nat.sub_lt_sub_right j.val 339 195 h j.isLt
  let k : Fin 144 := ⟨j.val - 195, hj⟩
  have he : 195 + (j.val - 195) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow195OK k
  unfold RouteRow195Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow195[j.val - 195]?.getD default)
    (blockIndex 195, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 195 (by decide)] using hk)
theorem RouteRow196Valid (j : Fin 339) (h : 196 ≤ j.val) :
    let route := (RouteRow196[j.val - 196]?).getD default
    gluing (present := flagsPresent) (blockIndex 196, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 196 < 143 := @Nat.sub_lt_sub_right j.val 339 196 h j.isLt
  let k : Fin 143 := ⟨j.val - 196, hj⟩
  have he : 196 + (j.val - 196) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow196OK k
  unfold RouteRow196Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow196[j.val - 196]?.getD default)
    (blockIndex 196, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 196 (by decide)] using hk)
theorem RouteRow197Valid (j : Fin 339) (h : 197 ≤ j.val) :
    let route := (RouteRow197[j.val - 197]?).getD default
    gluing (present := flagsPresent) (blockIndex 197, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 197 < 142 := @Nat.sub_lt_sub_right j.val 339 197 h j.isLt
  let k : Fin 142 := ⟨j.val - 197, hj⟩
  have he : 197 + (j.val - 197) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow197OK k
  unfold RouteRow197Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow197[j.val - 197]?.getD default)
    (blockIndex 197, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 197 (by decide)] using hk)
theorem RouteRow198Valid (j : Fin 339) (h : 198 ≤ j.val) :
    let route := (RouteRow198[j.val - 198]?).getD default
    gluing (present := flagsPresent) (blockIndex 198, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 198 < 141 := @Nat.sub_lt_sub_right j.val 339 198 h j.isLt
  let k : Fin 141 := ⟨j.val - 198, hj⟩
  have he : 198 + (j.val - 198) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow198OK k
  unfold RouteRow198Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow198[j.val - 198]?.getD default)
    (blockIndex 198, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 198 (by decide)] using hk)
theorem RouteRow199Valid (j : Fin 339) (h : 199 ≤ j.val) :
    let route := (RouteRow199[j.val - 199]?).getD default
    gluing (present := flagsPresent) (blockIndex 199, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 199 < 140 := @Nat.sub_lt_sub_right j.val 339 199 h j.isLt
  let k : Fin 140 := ⟨j.val - 199, hj⟩
  have he : 199 + (j.val - 199) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow199OK k
  unfold RouteRow199Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow199[j.val - 199]?.getD default)
    (blockIndex 199, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 199 (by decide)] using hk)
theorem RouteRow200Valid (j : Fin 339) (h : 200 ≤ j.val) :
    let route := (RouteRow200[j.val - 200]?).getD default
    gluing (present := flagsPresent) (blockIndex 200, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 200 < 139 := @Nat.sub_lt_sub_right j.val 339 200 h j.isLt
  let k : Fin 139 := ⟨j.val - 200, hj⟩
  have he : 200 + (j.val - 200) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow200OK k
  unfold RouteRow200Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow200[j.val - 200]?.getD default)
    (blockIndex 200, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 200 (by decide)] using hk)
theorem RouteRow201Valid (j : Fin 339) (h : 201 ≤ j.val) :
    let route := (RouteRow201[j.val - 201]?).getD default
    gluing (present := flagsPresent) (blockIndex 201, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 201 < 138 := @Nat.sub_lt_sub_right j.val 339 201 h j.isLt
  let k : Fin 138 := ⟨j.val - 201, hj⟩
  have he : 201 + (j.val - 201) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow201OK k
  unfold RouteRow201Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow201[j.val - 201]?.getD default)
    (blockIndex 201, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 201 (by decide)] using hk)
theorem RouteRow202Valid (j : Fin 339) (h : 202 ≤ j.val) :
    let route := (RouteRow202[j.val - 202]?).getD default
    gluing (present := flagsPresent) (blockIndex 202, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 202 < 137 := @Nat.sub_lt_sub_right j.val 339 202 h j.isLt
  let k : Fin 137 := ⟨j.val - 202, hj⟩
  have he : 202 + (j.val - 202) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow202OK k
  unfold RouteRow202Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow202[j.val - 202]?.getD default)
    (blockIndex 202, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 202 (by decide)] using hk)
theorem RouteRow203Valid (j : Fin 339) (h : 203 ≤ j.val) :
    let route := (RouteRow203[j.val - 203]?).getD default
    gluing (present := flagsPresent) (blockIndex 203, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 203 < 136 := @Nat.sub_lt_sub_right j.val 339 203 h j.isLt
  let k : Fin 136 := ⟨j.val - 203, hj⟩
  have he : 203 + (j.val - 203) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow203OK k
  unfold RouteRow203Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow203[j.val - 203]?.getD default)
    (blockIndex 203, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 203 (by decide)] using hk)
theorem RouteRow204Valid (j : Fin 339) (h : 204 ≤ j.val) :
    let route := (RouteRow204[j.val - 204]?).getD default
    gluing (present := flagsPresent) (blockIndex 204, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 204 < 135 := @Nat.sub_lt_sub_right j.val 339 204 h j.isLt
  let k : Fin 135 := ⟨j.val - 204, hj⟩
  have he : 204 + (j.val - 204) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow204OK k
  unfold RouteRow204Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow204[j.val - 204]?.getD default)
    (blockIndex 204, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 204 (by decide)] using hk)
theorem RouteRow205Valid (j : Fin 339) (h : 205 ≤ j.val) :
    let route := (RouteRow205[j.val - 205]?).getD default
    gluing (present := flagsPresent) (blockIndex 205, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 205 < 134 := @Nat.sub_lt_sub_right j.val 339 205 h j.isLt
  let k : Fin 134 := ⟨j.val - 205, hj⟩
  have he : 205 + (j.val - 205) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow205OK k
  unfold RouteRow205Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow205[j.val - 205]?.getD default)
    (blockIndex 205, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 205 (by decide)] using hk)
theorem RouteRow206Valid (j : Fin 339) (h : 206 ≤ j.val) :
    let route := (RouteRow206[j.val - 206]?).getD default
    gluing (present := flagsPresent) (blockIndex 206, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 206 < 133 := @Nat.sub_lt_sub_right j.val 339 206 h j.isLt
  let k : Fin 133 := ⟨j.val - 206, hj⟩
  have he : 206 + (j.val - 206) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow206OK k
  unfold RouteRow206Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow206[j.val - 206]?.getD default)
    (blockIndex 206, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 206 (by decide)] using hk)
theorem RouteRow207Valid (j : Fin 339) (h : 207 ≤ j.val) :
    let route := (RouteRow207[j.val - 207]?).getD default
    gluing (present := flagsPresent) (blockIndex 207, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 207 < 132 := @Nat.sub_lt_sub_right j.val 339 207 h j.isLt
  let k : Fin 132 := ⟨j.val - 207, hj⟩
  have he : 207 + (j.val - 207) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow207OK k
  unfold RouteRow207Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow207[j.val - 207]?.getD default)
    (blockIndex 207, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 207 (by decide)] using hk)
theorem RouteRow208Valid (j : Fin 339) (h : 208 ≤ j.val) :
    let route := (RouteRow208[j.val - 208]?).getD default
    gluing (present := flagsPresent) (blockIndex 208, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 208 < 131 := @Nat.sub_lt_sub_right j.val 339 208 h j.isLt
  let k : Fin 131 := ⟨j.val - 208, hj⟩
  have he : 208 + (j.val - 208) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow208OK k
  unfold RouteRow208Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow208[j.val - 208]?.getD default)
    (blockIndex 208, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 208 (by decide)] using hk)
theorem RouteRow209Valid (j : Fin 339) (h : 209 ≤ j.val) :
    let route := (RouteRow209[j.val - 209]?).getD default
    gluing (present := flagsPresent) (blockIndex 209, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 209 < 130 := @Nat.sub_lt_sub_right j.val 339 209 h j.isLt
  let k : Fin 130 := ⟨j.val - 209, hj⟩
  have he : 209 + (j.val - 209) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow209OK k
  unfold RouteRow209Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow209[j.val - 209]?.getD default)
    (blockIndex 209, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 209 (by decide)] using hk)
theorem RouteRow210Valid (j : Fin 339) (h : 210 ≤ j.val) :
    let route := (RouteRow210[j.val - 210]?).getD default
    gluing (present := flagsPresent) (blockIndex 210, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 210 < 129 := @Nat.sub_lt_sub_right j.val 339 210 h j.isLt
  let k : Fin 129 := ⟨j.val - 210, hj⟩
  have he : 210 + (j.val - 210) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow210OK k
  unfold RouteRow210Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow210[j.val - 210]?.getD default)
    (blockIndex 210, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 210 (by decide)] using hk)
theorem RouteRow211Valid (j : Fin 339) (h : 211 ≤ j.val) :
    let route := (RouteRow211[j.val - 211]?).getD default
    gluing (present := flagsPresent) (blockIndex 211, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 211 < 128 := @Nat.sub_lt_sub_right j.val 339 211 h j.isLt
  let k : Fin 128 := ⟨j.val - 211, hj⟩
  have he : 211 + (j.val - 211) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow211OK k
  unfold RouteRow211Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow211[j.val - 211]?.getD default)
    (blockIndex 211, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 211 (by decide)] using hk)
theorem RouteRow212Valid (j : Fin 339) (h : 212 ≤ j.val) :
    let route := (RouteRow212[j.val - 212]?).getD default
    gluing (present := flagsPresent) (blockIndex 212, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 212 < 127 := @Nat.sub_lt_sub_right j.val 339 212 h j.isLt
  let k : Fin 127 := ⟨j.val - 212, hj⟩
  have he : 212 + (j.val - 212) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow212OK k
  unfold RouteRow212Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow212[j.val - 212]?.getD default)
    (blockIndex 212, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 212 (by decide)] using hk)
theorem RouteRow213Valid (j : Fin 339) (h : 213 ≤ j.val) :
    let route := (RouteRow213[j.val - 213]?).getD default
    gluing (present := flagsPresent) (blockIndex 213, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 213 < 126 := @Nat.sub_lt_sub_right j.val 339 213 h j.isLt
  let k : Fin 126 := ⟨j.val - 213, hj⟩
  have he : 213 + (j.val - 213) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow213OK k
  unfold RouteRow213Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow213[j.val - 213]?.getD default)
    (blockIndex 213, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 213 (by decide)] using hk)
theorem RouteRow214Valid (j : Fin 339) (h : 214 ≤ j.val) :
    let route := (RouteRow214[j.val - 214]?).getD default
    gluing (present := flagsPresent) (blockIndex 214, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 214 < 125 := @Nat.sub_lt_sub_right j.val 339 214 h j.isLt
  let k : Fin 125 := ⟨j.val - 214, hj⟩
  have he : 214 + (j.val - 214) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow214OK k
  unfold RouteRow214Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow214[j.val - 214]?.getD default)
    (blockIndex 214, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 214 (by decide)] using hk)
theorem RouteRow215Valid (j : Fin 339) (h : 215 ≤ j.val) :
    let route := (RouteRow215[j.val - 215]?).getD default
    gluing (present := flagsPresent) (blockIndex 215, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 215 < 124 := @Nat.sub_lt_sub_right j.val 339 215 h j.isLt
  let k : Fin 124 := ⟨j.val - 215, hj⟩
  have he : 215 + (j.val - 215) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow215OK k
  unfold RouteRow215Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow215[j.val - 215]?.getD default)
    (blockIndex 215, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 215 (by decide)] using hk)
theorem RouteRow216Valid (j : Fin 339) (h : 216 ≤ j.val) :
    let route := (RouteRow216[j.val - 216]?).getD default
    gluing (present := flagsPresent) (blockIndex 216, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 216 < 123 := @Nat.sub_lt_sub_right j.val 339 216 h j.isLt
  let k : Fin 123 := ⟨j.val - 216, hj⟩
  have he : 216 + (j.val - 216) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow216OK k
  unfold RouteRow216Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow216[j.val - 216]?.getD default)
    (blockIndex 216, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 216 (by decide)] using hk)
theorem RouteRow217Valid (j : Fin 339) (h : 217 ≤ j.val) :
    let route := (RouteRow217[j.val - 217]?).getD default
    gluing (present := flagsPresent) (blockIndex 217, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 217 < 122 := @Nat.sub_lt_sub_right j.val 339 217 h j.isLt
  let k : Fin 122 := ⟨j.val - 217, hj⟩
  have he : 217 + (j.val - 217) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow217OK k
  unfold RouteRow217Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow217[j.val - 217]?.getD default)
    (blockIndex 217, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 217 (by decide)] using hk)
theorem RouteRow218Valid (j : Fin 339) (h : 218 ≤ j.val) :
    let route := (RouteRow218[j.val - 218]?).getD default
    gluing (present := flagsPresent) (blockIndex 218, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 218 < 121 := @Nat.sub_lt_sub_right j.val 339 218 h j.isLt
  let k : Fin 121 := ⟨j.val - 218, hj⟩
  have he : 218 + (j.val - 218) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow218OK k
  unfold RouteRow218Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow218[j.val - 218]?.getD default)
    (blockIndex 218, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 218 (by decide)] using hk)
theorem RouteRow219Valid (j : Fin 339) (h : 219 ≤ j.val) :
    let route := (RouteRow219[j.val - 219]?).getD default
    gluing (present := flagsPresent) (blockIndex 219, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 219 < 120 := @Nat.sub_lt_sub_right j.val 339 219 h j.isLt
  let k : Fin 120 := ⟨j.val - 219, hj⟩
  have he : 219 + (j.val - 219) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow219OK k
  unfold RouteRow219Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow219[j.val - 219]?.getD default)
    (blockIndex 219, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 219 (by decide)] using hk)
theorem RouteRow220Valid (j : Fin 339) (h : 220 ≤ j.val) :
    let route := (RouteRow220[j.val - 220]?).getD default
    gluing (present := flagsPresent) (blockIndex 220, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 220 < 119 := @Nat.sub_lt_sub_right j.val 339 220 h j.isLt
  let k : Fin 119 := ⟨j.val - 220, hj⟩
  have he : 220 + (j.val - 220) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow220OK k
  unfold RouteRow220Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow220[j.val - 220]?.getD default)
    (blockIndex 220, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 220 (by decide)] using hk)
theorem RouteRow221Valid (j : Fin 339) (h : 221 ≤ j.val) :
    let route := (RouteRow221[j.val - 221]?).getD default
    gluing (present := flagsPresent) (blockIndex 221, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 221 < 118 := @Nat.sub_lt_sub_right j.val 339 221 h j.isLt
  let k : Fin 118 := ⟨j.val - 221, hj⟩
  have he : 221 + (j.val - 221) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow221OK k
  unfold RouteRow221Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow221[j.val - 221]?.getD default)
    (blockIndex 221, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 221 (by decide)] using hk)
theorem RouteRow222Valid (j : Fin 339) (h : 222 ≤ j.val) :
    let route := (RouteRow222[j.val - 222]?).getD default
    gluing (present := flagsPresent) (blockIndex 222, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 222 < 117 := @Nat.sub_lt_sub_right j.val 339 222 h j.isLt
  let k : Fin 117 := ⟨j.val - 222, hj⟩
  have he : 222 + (j.val - 222) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow222OK k
  unfold RouteRow222Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow222[j.val - 222]?.getD default)
    (blockIndex 222, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 222 (by decide)] using hk)
theorem RouteRow223Valid (j : Fin 339) (h : 223 ≤ j.val) :
    let route := (RouteRow223[j.val - 223]?).getD default
    gluing (present := flagsPresent) (blockIndex 223, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 223 < 116 := @Nat.sub_lt_sub_right j.val 339 223 h j.isLt
  let k : Fin 116 := ⟨j.val - 223, hj⟩
  have he : 223 + (j.val - 223) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow223OK k
  unfold RouteRow223Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow223[j.val - 223]?.getD default)
    (blockIndex 223, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 223 (by decide)] using hk)
theorem RouteRow224Valid (j : Fin 339) (h : 224 ≤ j.val) :
    let route := (RouteRow224[j.val - 224]?).getD default
    gluing (present := flagsPresent) (blockIndex 224, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 224 < 115 := @Nat.sub_lt_sub_right j.val 339 224 h j.isLt
  let k : Fin 115 := ⟨j.val - 224, hj⟩
  have he : 224 + (j.val - 224) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow224OK k
  unfold RouteRow224Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow224[j.val - 224]?.getD default)
    (blockIndex 224, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 224 (by decide)] using hk)
theorem RouteRow225Valid (j : Fin 339) (h : 225 ≤ j.val) :
    let route := (RouteRow225[j.val - 225]?).getD default
    gluing (present := flagsPresent) (blockIndex 225, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 225 < 114 := @Nat.sub_lt_sub_right j.val 339 225 h j.isLt
  let k : Fin 114 := ⟨j.val - 225, hj⟩
  have he : 225 + (j.val - 225) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow225OK k
  unfold RouteRow225Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow225[j.val - 225]?.getD default)
    (blockIndex 225, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 225 (by decide)] using hk)
theorem RouteRow226Valid (j : Fin 339) (h : 226 ≤ j.val) :
    let route := (RouteRow226[j.val - 226]?).getD default
    gluing (present := flagsPresent) (blockIndex 226, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 226 < 113 := @Nat.sub_lt_sub_right j.val 339 226 h j.isLt
  let k : Fin 113 := ⟨j.val - 226, hj⟩
  have he : 226 + (j.val - 226) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow226OK k
  unfold RouteRow226Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow226[j.val - 226]?.getD default)
    (blockIndex 226, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 226 (by decide)] using hk)
theorem RouteRow227Valid (j : Fin 339) (h : 227 ≤ j.val) :
    let route := (RouteRow227[j.val - 227]?).getD default
    gluing (present := flagsPresent) (blockIndex 227, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 227 < 112 := @Nat.sub_lt_sub_right j.val 339 227 h j.isLt
  let k : Fin 112 := ⟨j.val - 227, hj⟩
  have he : 227 + (j.val - 227) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow227OK k
  unfold RouteRow227Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow227[j.val - 227]?.getD default)
    (blockIndex 227, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 227 (by decide)] using hk)
theorem RouteRow228Valid (j : Fin 339) (h : 228 ≤ j.val) :
    let route := (RouteRow228[j.val - 228]?).getD default
    gluing (present := flagsPresent) (blockIndex 228, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 228 < 111 := @Nat.sub_lt_sub_right j.val 339 228 h j.isLt
  let k : Fin 111 := ⟨j.val - 228, hj⟩
  have he : 228 + (j.val - 228) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow228OK k
  unfold RouteRow228Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow228[j.val - 228]?.getD default)
    (blockIndex 228, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 228 (by decide)] using hk)
theorem RouteRow229Valid (j : Fin 339) (h : 229 ≤ j.val) :
    let route := (RouteRow229[j.val - 229]?).getD default
    gluing (present := flagsPresent) (blockIndex 229, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 229 < 110 := @Nat.sub_lt_sub_right j.val 339 229 h j.isLt
  let k : Fin 110 := ⟨j.val - 229, hj⟩
  have he : 229 + (j.val - 229) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow229OK k
  unfold RouteRow229Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow229[j.val - 229]?.getD default)
    (blockIndex 229, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 229 (by decide)] using hk)
theorem RouteRow230Valid (j : Fin 339) (h : 230 ≤ j.val) :
    let route := (RouteRow230[j.val - 230]?).getD default
    gluing (present := flagsPresent) (blockIndex 230, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 230 < 109 := @Nat.sub_lt_sub_right j.val 339 230 h j.isLt
  let k : Fin 109 := ⟨j.val - 230, hj⟩
  have he : 230 + (j.val - 230) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow230OK k
  unfold RouteRow230Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow230[j.val - 230]?.getD default)
    (blockIndex 230, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 230 (by decide)] using hk)
theorem RouteRow231Valid (j : Fin 339) (h : 231 ≤ j.val) :
    let route := (RouteRow231[j.val - 231]?).getD default
    gluing (present := flagsPresent) (blockIndex 231, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 231 < 108 := @Nat.sub_lt_sub_right j.val 339 231 h j.isLt
  let k : Fin 108 := ⟨j.val - 231, hj⟩
  have he : 231 + (j.val - 231) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow231OK k
  unfold RouteRow231Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow231[j.val - 231]?.getD default)
    (blockIndex 231, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 231 (by decide)] using hk)
theorem RouteRow232Valid (j : Fin 339) (h : 232 ≤ j.val) :
    let route := (RouteRow232[j.val - 232]?).getD default
    gluing (present := flagsPresent) (blockIndex 232, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 232 < 107 := @Nat.sub_lt_sub_right j.val 339 232 h j.isLt
  let k : Fin 107 := ⟨j.val - 232, hj⟩
  have he : 232 + (j.val - 232) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow232OK k
  unfold RouteRow232Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow232[j.val - 232]?.getD default)
    (blockIndex 232, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 232 (by decide)] using hk)
theorem RouteRow233Valid (j : Fin 339) (h : 233 ≤ j.val) :
    let route := (RouteRow233[j.val - 233]?).getD default
    gluing (present := flagsPresent) (blockIndex 233, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 233 < 106 := @Nat.sub_lt_sub_right j.val 339 233 h j.isLt
  let k : Fin 106 := ⟨j.val - 233, hj⟩
  have he : 233 + (j.val - 233) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow233OK k
  unfold RouteRow233Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow233[j.val - 233]?.getD default)
    (blockIndex 233, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 233 (by decide)] using hk)
theorem RouteRow234Valid (j : Fin 339) (h : 234 ≤ j.val) :
    let route := (RouteRow234[j.val - 234]?).getD default
    gluing (present := flagsPresent) (blockIndex 234, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 234 < 105 := @Nat.sub_lt_sub_right j.val 339 234 h j.isLt
  let k : Fin 105 := ⟨j.val - 234, hj⟩
  have he : 234 + (j.val - 234) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow234OK k
  unfold RouteRow234Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow234[j.val - 234]?.getD default)
    (blockIndex 234, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 234 (by decide)] using hk)
theorem RouteRow235Valid (j : Fin 339) (h : 235 ≤ j.val) :
    let route := (RouteRow235[j.val - 235]?).getD default
    gluing (present := flagsPresent) (blockIndex 235, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 235 < 104 := @Nat.sub_lt_sub_right j.val 339 235 h j.isLt
  let k : Fin 104 := ⟨j.val - 235, hj⟩
  have he : 235 + (j.val - 235) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow235OK k
  unfold RouteRow235Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow235[j.val - 235]?.getD default)
    (blockIndex 235, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 235 (by decide)] using hk)
theorem RouteRow236Valid (j : Fin 339) (h : 236 ≤ j.val) :
    let route := (RouteRow236[j.val - 236]?).getD default
    gluing (present := flagsPresent) (blockIndex 236, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 236 < 103 := @Nat.sub_lt_sub_right j.val 339 236 h j.isLt
  let k : Fin 103 := ⟨j.val - 236, hj⟩
  have he : 236 + (j.val - 236) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow236OK k
  unfold RouteRow236Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow236[j.val - 236]?.getD default)
    (blockIndex 236, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 236 (by decide)] using hk)
theorem RouteRow237Valid (j : Fin 339) (h : 237 ≤ j.val) :
    let route := (RouteRow237[j.val - 237]?).getD default
    gluing (present := flagsPresent) (blockIndex 237, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 237 < 102 := @Nat.sub_lt_sub_right j.val 339 237 h j.isLt
  let k : Fin 102 := ⟨j.val - 237, hj⟩
  have he : 237 + (j.val - 237) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow237OK k
  unfold RouteRow237Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow237[j.val - 237]?.getD default)
    (blockIndex 237, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 237 (by decide)] using hk)
theorem RouteRow238Valid (j : Fin 339) (h : 238 ≤ j.val) :
    let route := (RouteRow238[j.val - 238]?).getD default
    gluing (present := flagsPresent) (blockIndex 238, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 238 < 101 := @Nat.sub_lt_sub_right j.val 339 238 h j.isLt
  let k : Fin 101 := ⟨j.val - 238, hj⟩
  have he : 238 + (j.val - 238) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow238OK k
  unfold RouteRow238Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow238[j.val - 238]?.getD default)
    (blockIndex 238, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 238 (by decide)] using hk)
theorem RouteRow239Valid (j : Fin 339) (h : 239 ≤ j.val) :
    let route := (RouteRow239[j.val - 239]?).getD default
    gluing (present := flagsPresent) (blockIndex 239, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 239 < 100 := @Nat.sub_lt_sub_right j.val 339 239 h j.isLt
  let k : Fin 100 := ⟨j.val - 239, hj⟩
  have he : 239 + (j.val - 239) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow239OK k
  unfold RouteRow239Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow239[j.val - 239]?.getD default)
    (blockIndex 239, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 239 (by decide)] using hk)
theorem RouteRow240Valid (j : Fin 339) (h : 240 ≤ j.val) :
    let route := (RouteRow240[j.val - 240]?).getD default
    gluing (present := flagsPresent) (blockIndex 240, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 240 < 99 := @Nat.sub_lt_sub_right j.val 339 240 h j.isLt
  let k : Fin 99 := ⟨j.val - 240, hj⟩
  have he : 240 + (j.val - 240) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow240OK k
  unfold RouteRow240Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow240[j.val - 240]?.getD default)
    (blockIndex 240, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 240 (by decide)] using hk)
theorem RouteRow241Valid (j : Fin 339) (h : 241 ≤ j.val) :
    let route := (RouteRow241[j.val - 241]?).getD default
    gluing (present := flagsPresent) (blockIndex 241, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 241 < 98 := @Nat.sub_lt_sub_right j.val 339 241 h j.isLt
  let k : Fin 98 := ⟨j.val - 241, hj⟩
  have he : 241 + (j.val - 241) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow241OK k
  unfold RouteRow241Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow241[j.val - 241]?.getD default)
    (blockIndex 241, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 241 (by decide)] using hk)
theorem RouteRow242Valid (j : Fin 339) (h : 242 ≤ j.val) :
    let route := (RouteRow242[j.val - 242]?).getD default
    gluing (present := flagsPresent) (blockIndex 242, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 242 < 97 := @Nat.sub_lt_sub_right j.val 339 242 h j.isLt
  let k : Fin 97 := ⟨j.val - 242, hj⟩
  have he : 242 + (j.val - 242) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow242OK k
  unfold RouteRow242Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow242[j.val - 242]?.getD default)
    (blockIndex 242, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 242 (by decide)] using hk)
theorem RouteRow243Valid (j : Fin 339) (h : 243 ≤ j.val) :
    let route := (RouteRow243[j.val - 243]?).getD default
    gluing (present := flagsPresent) (blockIndex 243, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 243 < 96 := @Nat.sub_lt_sub_right j.val 339 243 h j.isLt
  let k : Fin 96 := ⟨j.val - 243, hj⟩
  have he : 243 + (j.val - 243) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow243OK k
  unfold RouteRow243Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow243[j.val - 243]?.getD default)
    (blockIndex 243, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 243 (by decide)] using hk)
theorem RouteRow244Valid (j : Fin 339) (h : 244 ≤ j.val) :
    let route := (RouteRow244[j.val - 244]?).getD default
    gluing (present := flagsPresent) (blockIndex 244, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 244 < 95 := @Nat.sub_lt_sub_right j.val 339 244 h j.isLt
  let k : Fin 95 := ⟨j.val - 244, hj⟩
  have he : 244 + (j.val - 244) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow244OK k
  unfold RouteRow244Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow244[j.val - 244]?.getD default)
    (blockIndex 244, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 244 (by decide)] using hk)
theorem RouteRow245Valid (j : Fin 339) (h : 245 ≤ j.val) :
    let route := (RouteRow245[j.val - 245]?).getD default
    gluing (present := flagsPresent) (blockIndex 245, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 245 < 94 := @Nat.sub_lt_sub_right j.val 339 245 h j.isLt
  let k : Fin 94 := ⟨j.val - 245, hj⟩
  have he : 245 + (j.val - 245) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow245OK k
  unfold RouteRow245Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow245[j.val - 245]?.getD default)
    (blockIndex 245, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 245 (by decide)] using hk)
theorem RouteRow246Valid (j : Fin 339) (h : 246 ≤ j.val) :
    let route := (RouteRow246[j.val - 246]?).getD default
    gluing (present := flagsPresent) (blockIndex 246, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 246 < 93 := @Nat.sub_lt_sub_right j.val 339 246 h j.isLt
  let k : Fin 93 := ⟨j.val - 246, hj⟩
  have he : 246 + (j.val - 246) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow246OK k
  unfold RouteRow246Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow246[j.val - 246]?.getD default)
    (blockIndex 246, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 246 (by decide)] using hk)
theorem RouteRow247Valid (j : Fin 339) (h : 247 ≤ j.val) :
    let route := (RouteRow247[j.val - 247]?).getD default
    gluing (present := flagsPresent) (blockIndex 247, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 247 < 92 := @Nat.sub_lt_sub_right j.val 339 247 h j.isLt
  let k : Fin 92 := ⟨j.val - 247, hj⟩
  have he : 247 + (j.val - 247) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow247OK k
  unfold RouteRow247Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow247[j.val - 247]?.getD default)
    (blockIndex 247, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 247 (by decide)] using hk)
theorem RouteRow248Valid (j : Fin 339) (h : 248 ≤ j.val) :
    let route := (RouteRow248[j.val - 248]?).getD default
    gluing (present := flagsPresent) (blockIndex 248, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 248 < 91 := @Nat.sub_lt_sub_right j.val 339 248 h j.isLt
  let k : Fin 91 := ⟨j.val - 248, hj⟩
  have he : 248 + (j.val - 248) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow248OK k
  unfold RouteRow248Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow248[j.val - 248]?.getD default)
    (blockIndex 248, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 248 (by decide)] using hk)
theorem RouteRow249Valid (j : Fin 339) (h : 249 ≤ j.val) :
    let route := (RouteRow249[j.val - 249]?).getD default
    gluing (present := flagsPresent) (blockIndex 249, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 249 < 90 := @Nat.sub_lt_sub_right j.val 339 249 h j.isLt
  let k : Fin 90 := ⟨j.val - 249, hj⟩
  have he : 249 + (j.val - 249) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow249OK k
  unfold RouteRow249Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow249[j.val - 249]?.getD default)
    (blockIndex 249, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 249 (by decide)] using hk)
theorem RouteRow250Valid (j : Fin 339) (h : 250 ≤ j.val) :
    let route := (RouteRow250[j.val - 250]?).getD default
    gluing (present := flagsPresent) (blockIndex 250, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 250 < 89 := @Nat.sub_lt_sub_right j.val 339 250 h j.isLt
  let k : Fin 89 := ⟨j.val - 250, hj⟩
  have he : 250 + (j.val - 250) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow250OK k
  unfold RouteRow250Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow250[j.val - 250]?.getD default)
    (blockIndex 250, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 250 (by decide)] using hk)
theorem RouteRow251Valid (j : Fin 339) (h : 251 ≤ j.val) :
    let route := (RouteRow251[j.val - 251]?).getD default
    gluing (present := flagsPresent) (blockIndex 251, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 251 < 88 := @Nat.sub_lt_sub_right j.val 339 251 h j.isLt
  let k : Fin 88 := ⟨j.val - 251, hj⟩
  have he : 251 + (j.val - 251) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow251OK k
  unfold RouteRow251Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow251[j.val - 251]?.getD default)
    (blockIndex 251, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 251 (by decide)] using hk)
theorem RouteRow252Valid (j : Fin 339) (h : 252 ≤ j.val) :
    let route := (RouteRow252[j.val - 252]?).getD default
    gluing (present := flagsPresent) (blockIndex 252, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 252 < 87 := @Nat.sub_lt_sub_right j.val 339 252 h j.isLt
  let k : Fin 87 := ⟨j.val - 252, hj⟩
  have he : 252 + (j.val - 252) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow252OK k
  unfold RouteRow252Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow252[j.val - 252]?.getD default)
    (blockIndex 252, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 252 (by decide)] using hk)
theorem RouteRow253Valid (j : Fin 339) (h : 253 ≤ j.val) :
    let route := (RouteRow253[j.val - 253]?).getD default
    gluing (present := flagsPresent) (blockIndex 253, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 253 < 86 := @Nat.sub_lt_sub_right j.val 339 253 h j.isLt
  let k : Fin 86 := ⟨j.val - 253, hj⟩
  have he : 253 + (j.val - 253) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow253OK k
  unfold RouteRow253Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow253[j.val - 253]?.getD default)
    (blockIndex 253, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 253 (by decide)] using hk)
theorem RouteRow254Valid (j : Fin 339) (h : 254 ≤ j.val) :
    let route := (RouteRow254[j.val - 254]?).getD default
    gluing (present := flagsPresent) (blockIndex 254, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 254 < 85 := @Nat.sub_lt_sub_right j.val 339 254 h j.isLt
  let k : Fin 85 := ⟨j.val - 254, hj⟩
  have he : 254 + (j.val - 254) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow254OK k
  unfold RouteRow254Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow254[j.val - 254]?.getD default)
    (blockIndex 254, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 254 (by decide)] using hk)
theorem RouteRow255Valid (j : Fin 339) (h : 255 ≤ j.val) :
    let route := (RouteRow255[j.val - 255]?).getD default
    gluing (present := flagsPresent) (blockIndex 255, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 255 < 84 := @Nat.sub_lt_sub_right j.val 339 255 h j.isLt
  let k : Fin 84 := ⟨j.val - 255, hj⟩
  have he : 255 + (j.val - 255) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow255OK k
  unfold RouteRow255Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow255[j.val - 255]?.getD default)
    (blockIndex 255, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 255 (by decide)] using hk)
theorem RouteRow256Valid (j : Fin 339) (h : 256 ≤ j.val) :
    let route := (RouteRow256[j.val - 256]?).getD default
    gluing (present := flagsPresent) (blockIndex 256, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 256 < 83 := @Nat.sub_lt_sub_right j.val 339 256 h j.isLt
  let k : Fin 83 := ⟨j.val - 256, hj⟩
  have he : 256 + (j.val - 256) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow256OK k
  unfold RouteRow256Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow256[j.val - 256]?.getD default)
    (blockIndex 256, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 256 (by decide)] using hk)
theorem RouteRow257Valid (j : Fin 339) (h : 257 ≤ j.val) :
    let route := (RouteRow257[j.val - 257]?).getD default
    gluing (present := flagsPresent) (blockIndex 257, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 257 < 82 := @Nat.sub_lt_sub_right j.val 339 257 h j.isLt
  let k : Fin 82 := ⟨j.val - 257, hj⟩
  have he : 257 + (j.val - 257) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow257OK k
  unfold RouteRow257Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow257[j.val - 257]?.getD default)
    (blockIndex 257, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 257 (by decide)] using hk)
theorem RouteRow258Valid (j : Fin 339) (h : 258 ≤ j.val) :
    let route := (RouteRow258[j.val - 258]?).getD default
    gluing (present := flagsPresent) (blockIndex 258, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 258 < 81 := @Nat.sub_lt_sub_right j.val 339 258 h j.isLt
  let k : Fin 81 := ⟨j.val - 258, hj⟩
  have he : 258 + (j.val - 258) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow258OK k
  unfold RouteRow258Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow258[j.val - 258]?.getD default)
    (blockIndex 258, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 258 (by decide)] using hk)
theorem RouteRow259Valid (j : Fin 339) (h : 259 ≤ j.val) :
    let route := (RouteRow259[j.val - 259]?).getD default
    gluing (present := flagsPresent) (blockIndex 259, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 259 < 80 := @Nat.sub_lt_sub_right j.val 339 259 h j.isLt
  let k : Fin 80 := ⟨j.val - 259, hj⟩
  have he : 259 + (j.val - 259) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow259OK k
  unfold RouteRow259Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow259[j.val - 259]?.getD default)
    (blockIndex 259, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 259 (by decide)] using hk)
theorem RouteRow260Valid (j : Fin 339) (h : 260 ≤ j.val) :
    let route := (RouteRow260[j.val - 260]?).getD default
    gluing (present := flagsPresent) (blockIndex 260, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 260 < 79 := @Nat.sub_lt_sub_right j.val 339 260 h j.isLt
  let k : Fin 79 := ⟨j.val - 260, hj⟩
  have he : 260 + (j.val - 260) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow260OK k
  unfold RouteRow260Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow260[j.val - 260]?.getD default)
    (blockIndex 260, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 260 (by decide)] using hk)
theorem RouteRow261Valid (j : Fin 339) (h : 261 ≤ j.val) :
    let route := (RouteRow261[j.val - 261]?).getD default
    gluing (present := flagsPresent) (blockIndex 261, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 261 < 78 := @Nat.sub_lt_sub_right j.val 339 261 h j.isLt
  let k : Fin 78 := ⟨j.val - 261, hj⟩
  have he : 261 + (j.val - 261) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow261OK k
  unfold RouteRow261Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow261[j.val - 261]?.getD default)
    (blockIndex 261, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 261 (by decide)] using hk)
theorem RouteRow262Valid (j : Fin 339) (h : 262 ≤ j.val) :
    let route := (RouteRow262[j.val - 262]?).getD default
    gluing (present := flagsPresent) (blockIndex 262, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 262 < 77 := @Nat.sub_lt_sub_right j.val 339 262 h j.isLt
  let k : Fin 77 := ⟨j.val - 262, hj⟩
  have he : 262 + (j.val - 262) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow262OK k
  unfold RouteRow262Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow262[j.val - 262]?.getD default)
    (blockIndex 262, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 262 (by decide)] using hk)
theorem RouteRow263Valid (j : Fin 339) (h : 263 ≤ j.val) :
    let route := (RouteRow263[j.val - 263]?).getD default
    gluing (present := flagsPresent) (blockIndex 263, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 263 < 76 := @Nat.sub_lt_sub_right j.val 339 263 h j.isLt
  let k : Fin 76 := ⟨j.val - 263, hj⟩
  have he : 263 + (j.val - 263) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow263OK k
  unfold RouteRow263Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow263[j.val - 263]?.getD default)
    (blockIndex 263, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 263 (by decide)] using hk)
theorem RouteRow264Valid (j : Fin 339) (h : 264 ≤ j.val) :
    let route := (RouteRow264[j.val - 264]?).getD default
    gluing (present := flagsPresent) (blockIndex 264, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 264 < 75 := @Nat.sub_lt_sub_right j.val 339 264 h j.isLt
  let k : Fin 75 := ⟨j.val - 264, hj⟩
  have he : 264 + (j.val - 264) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow264OK k
  unfold RouteRow264Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow264[j.val - 264]?.getD default)
    (blockIndex 264, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 264 (by decide)] using hk)
theorem RouteRow265Valid (j : Fin 339) (h : 265 ≤ j.val) :
    let route := (RouteRow265[j.val - 265]?).getD default
    gluing (present := flagsPresent) (blockIndex 265, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 265 < 74 := @Nat.sub_lt_sub_right j.val 339 265 h j.isLt
  let k : Fin 74 := ⟨j.val - 265, hj⟩
  have he : 265 + (j.val - 265) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow265OK k
  unfold RouteRow265Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow265[j.val - 265]?.getD default)
    (blockIndex 265, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 265 (by decide)] using hk)
theorem RouteRow266Valid (j : Fin 339) (h : 266 ≤ j.val) :
    let route := (RouteRow266[j.val - 266]?).getD default
    gluing (present := flagsPresent) (blockIndex 266, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 266 < 73 := @Nat.sub_lt_sub_right j.val 339 266 h j.isLt
  let k : Fin 73 := ⟨j.val - 266, hj⟩
  have he : 266 + (j.val - 266) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow266OK k
  unfold RouteRow266Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow266[j.val - 266]?.getD default)
    (blockIndex 266, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 266 (by decide)] using hk)
theorem RouteRow267Valid (j : Fin 339) (h : 267 ≤ j.val) :
    let route := (RouteRow267[j.val - 267]?).getD default
    gluing (present := flagsPresent) (blockIndex 267, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 267 < 72 := @Nat.sub_lt_sub_right j.val 339 267 h j.isLt
  let k : Fin 72 := ⟨j.val - 267, hj⟩
  have he : 267 + (j.val - 267) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow267OK k
  unfold RouteRow267Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow267[j.val - 267]?.getD default)
    (blockIndex 267, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 267 (by decide)] using hk)
theorem RouteRow268Valid (j : Fin 339) (h : 268 ≤ j.val) :
    let route := (RouteRow268[j.val - 268]?).getD default
    gluing (present := flagsPresent) (blockIndex 268, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 268 < 71 := @Nat.sub_lt_sub_right j.val 339 268 h j.isLt
  let k : Fin 71 := ⟨j.val - 268, hj⟩
  have he : 268 + (j.val - 268) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow268OK k
  unfold RouteRow268Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow268[j.val - 268]?.getD default)
    (blockIndex 268, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 268 (by decide)] using hk)
theorem RouteRow269Valid (j : Fin 339) (h : 269 ≤ j.val) :
    let route := (RouteRow269[j.val - 269]?).getD default
    gluing (present := flagsPresent) (blockIndex 269, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 269 < 70 := @Nat.sub_lt_sub_right j.val 339 269 h j.isLt
  let k : Fin 70 := ⟨j.val - 269, hj⟩
  have he : 269 + (j.val - 269) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow269OK k
  unfold RouteRow269Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow269[j.val - 269]?.getD default)
    (blockIndex 269, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 269 (by decide)] using hk)
theorem RouteRow270Valid (j : Fin 339) (h : 270 ≤ j.val) :
    let route := (RouteRow270[j.val - 270]?).getD default
    gluing (present := flagsPresent) (blockIndex 270, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 270 < 69 := @Nat.sub_lt_sub_right j.val 339 270 h j.isLt
  let k : Fin 69 := ⟨j.val - 270, hj⟩
  have he : 270 + (j.val - 270) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow270OK k
  unfold RouteRow270Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow270[j.val - 270]?.getD default)
    (blockIndex 270, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 270 (by decide)] using hk)
theorem RouteRow271Valid (j : Fin 339) (h : 271 ≤ j.val) :
    let route := (RouteRow271[j.val - 271]?).getD default
    gluing (present := flagsPresent) (blockIndex 271, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 271 < 68 := @Nat.sub_lt_sub_right j.val 339 271 h j.isLt
  let k : Fin 68 := ⟨j.val - 271, hj⟩
  have he : 271 + (j.val - 271) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow271OK k
  unfold RouteRow271Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow271[j.val - 271]?.getD default)
    (blockIndex 271, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 271 (by decide)] using hk)
theorem RouteRow272Valid (j : Fin 339) (h : 272 ≤ j.val) :
    let route := (RouteRow272[j.val - 272]?).getD default
    gluing (present := flagsPresent) (blockIndex 272, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 272 < 67 := @Nat.sub_lt_sub_right j.val 339 272 h j.isLt
  let k : Fin 67 := ⟨j.val - 272, hj⟩
  have he : 272 + (j.val - 272) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow272OK k
  unfold RouteRow272Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow272[j.val - 272]?.getD default)
    (blockIndex 272, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 272 (by decide)] using hk)
theorem RouteRow273Valid (j : Fin 339) (h : 273 ≤ j.val) :
    let route := (RouteRow273[j.val - 273]?).getD default
    gluing (present := flagsPresent) (blockIndex 273, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 273 < 66 := @Nat.sub_lt_sub_right j.val 339 273 h j.isLt
  let k : Fin 66 := ⟨j.val - 273, hj⟩
  have he : 273 + (j.val - 273) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow273OK k
  unfold RouteRow273Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow273[j.val - 273]?.getD default)
    (blockIndex 273, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 273 (by decide)] using hk)
theorem RouteRow274Valid (j : Fin 339) (h : 274 ≤ j.val) :
    let route := (RouteRow274[j.val - 274]?).getD default
    gluing (present := flagsPresent) (blockIndex 274, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 274 < 65 := @Nat.sub_lt_sub_right j.val 339 274 h j.isLt
  let k : Fin 65 := ⟨j.val - 274, hj⟩
  have he : 274 + (j.val - 274) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow274OK k
  unfold RouteRow274Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow274[j.val - 274]?.getD default)
    (blockIndex 274, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 274 (by decide)] using hk)
theorem RouteRow275Valid (j : Fin 339) (h : 275 ≤ j.val) :
    let route := (RouteRow275[j.val - 275]?).getD default
    gluing (present := flagsPresent) (blockIndex 275, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 275 < 64 := @Nat.sub_lt_sub_right j.val 339 275 h j.isLt
  let k : Fin 64 := ⟨j.val - 275, hj⟩
  have he : 275 + (j.val - 275) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow275OK k
  unfold RouteRow275Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow275[j.val - 275]?.getD default)
    (blockIndex 275, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 275 (by decide)] using hk)
theorem RouteRow276Valid (j : Fin 339) (h : 276 ≤ j.val) :
    let route := (RouteRow276[j.val - 276]?).getD default
    gluing (present := flagsPresent) (blockIndex 276, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 276 < 63 := @Nat.sub_lt_sub_right j.val 339 276 h j.isLt
  let k : Fin 63 := ⟨j.val - 276, hj⟩
  have he : 276 + (j.val - 276) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow276OK k
  unfold RouteRow276Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow276[j.val - 276]?.getD default)
    (blockIndex 276, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 276 (by decide)] using hk)
theorem RouteRow277Valid (j : Fin 339) (h : 277 ≤ j.val) :
    let route := (RouteRow277[j.val - 277]?).getD default
    gluing (present := flagsPresent) (blockIndex 277, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 277 < 62 := @Nat.sub_lt_sub_right j.val 339 277 h j.isLt
  let k : Fin 62 := ⟨j.val - 277, hj⟩
  have he : 277 + (j.val - 277) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow277OK k
  unfold RouteRow277Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow277[j.val - 277]?.getD default)
    (blockIndex 277, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 277 (by decide)] using hk)
theorem RouteRow278Valid (j : Fin 339) (h : 278 ≤ j.val) :
    let route := (RouteRow278[j.val - 278]?).getD default
    gluing (present := flagsPresent) (blockIndex 278, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 278 < 61 := @Nat.sub_lt_sub_right j.val 339 278 h j.isLt
  let k : Fin 61 := ⟨j.val - 278, hj⟩
  have he : 278 + (j.val - 278) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow278OK k
  unfold RouteRow278Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow278[j.val - 278]?.getD default)
    (blockIndex 278, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 278 (by decide)] using hk)
theorem RouteRow279Valid (j : Fin 339) (h : 279 ≤ j.val) :
    let route := (RouteRow279[j.val - 279]?).getD default
    gluing (present := flagsPresent) (blockIndex 279, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 279 < 60 := @Nat.sub_lt_sub_right j.val 339 279 h j.isLt
  let k : Fin 60 := ⟨j.val - 279, hj⟩
  have he : 279 + (j.val - 279) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow279OK k
  unfold RouteRow279Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow279[j.val - 279]?.getD default)
    (blockIndex 279, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 279 (by decide)] using hk)
theorem RouteRow280Valid (j : Fin 339) (h : 280 ≤ j.val) :
    let route := (RouteRow280[j.val - 280]?).getD default
    gluing (present := flagsPresent) (blockIndex 280, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 280 < 59 := @Nat.sub_lt_sub_right j.val 339 280 h j.isLt
  let k : Fin 59 := ⟨j.val - 280, hj⟩
  have he : 280 + (j.val - 280) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow280OK k
  unfold RouteRow280Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow280[j.val - 280]?.getD default)
    (blockIndex 280, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 280 (by decide)] using hk)
theorem RouteRow281Valid (j : Fin 339) (h : 281 ≤ j.val) :
    let route := (RouteRow281[j.val - 281]?).getD default
    gluing (present := flagsPresent) (blockIndex 281, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 281 < 58 := @Nat.sub_lt_sub_right j.val 339 281 h j.isLt
  let k : Fin 58 := ⟨j.val - 281, hj⟩
  have he : 281 + (j.val - 281) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow281OK k
  unfold RouteRow281Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow281[j.val - 281]?.getD default)
    (blockIndex 281, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 281 (by decide)] using hk)
theorem RouteRow282Valid (j : Fin 339) (h : 282 ≤ j.val) :
    let route := (RouteRow282[j.val - 282]?).getD default
    gluing (present := flagsPresent) (blockIndex 282, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 282 < 57 := @Nat.sub_lt_sub_right j.val 339 282 h j.isLt
  let k : Fin 57 := ⟨j.val - 282, hj⟩
  have he : 282 + (j.val - 282) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow282OK k
  unfold RouteRow282Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow282[j.val - 282]?.getD default)
    (blockIndex 282, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 282 (by decide)] using hk)
theorem RouteRow283Valid (j : Fin 339) (h : 283 ≤ j.val) :
    let route := (RouteRow283[j.val - 283]?).getD default
    gluing (present := flagsPresent) (blockIndex 283, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 283 < 56 := @Nat.sub_lt_sub_right j.val 339 283 h j.isLt
  let k : Fin 56 := ⟨j.val - 283, hj⟩
  have he : 283 + (j.val - 283) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow283OK k
  unfold RouteRow283Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow283[j.val - 283]?.getD default)
    (blockIndex 283, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 283 (by decide)] using hk)
theorem RouteRow284Valid (j : Fin 339) (h : 284 ≤ j.val) :
    let route := (RouteRow284[j.val - 284]?).getD default
    gluing (present := flagsPresent) (blockIndex 284, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 284 < 55 := @Nat.sub_lt_sub_right j.val 339 284 h j.isLt
  let k : Fin 55 := ⟨j.val - 284, hj⟩
  have he : 284 + (j.val - 284) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow284OK k
  unfold RouteRow284Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow284[j.val - 284]?.getD default)
    (blockIndex 284, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 284 (by decide)] using hk)
theorem RouteRow285Valid (j : Fin 339) (h : 285 ≤ j.val) :
    let route := (RouteRow285[j.val - 285]?).getD default
    gluing (present := flagsPresent) (blockIndex 285, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 285 < 54 := @Nat.sub_lt_sub_right j.val 339 285 h j.isLt
  let k : Fin 54 := ⟨j.val - 285, hj⟩
  have he : 285 + (j.val - 285) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow285OK k
  unfold RouteRow285Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow285[j.val - 285]?.getD default)
    (blockIndex 285, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 285 (by decide)] using hk)
theorem RouteRow286Valid (j : Fin 339) (h : 286 ≤ j.val) :
    let route := (RouteRow286[j.val - 286]?).getD default
    gluing (present := flagsPresent) (blockIndex 286, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 286 < 53 := @Nat.sub_lt_sub_right j.val 339 286 h j.isLt
  let k : Fin 53 := ⟨j.val - 286, hj⟩
  have he : 286 + (j.val - 286) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow286OK k
  unfold RouteRow286Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow286[j.val - 286]?.getD default)
    (blockIndex 286, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 286 (by decide)] using hk)
theorem RouteRow287Valid (j : Fin 339) (h : 287 ≤ j.val) :
    let route := (RouteRow287[j.val - 287]?).getD default
    gluing (present := flagsPresent) (blockIndex 287, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 287 < 52 := @Nat.sub_lt_sub_right j.val 339 287 h j.isLt
  let k : Fin 52 := ⟨j.val - 287, hj⟩
  have he : 287 + (j.val - 287) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow287OK k
  unfold RouteRow287Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow287[j.val - 287]?.getD default)
    (blockIndex 287, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 287 (by decide)] using hk)
theorem RouteRow288Valid (j : Fin 339) (h : 288 ≤ j.val) :
    let route := (RouteRow288[j.val - 288]?).getD default
    gluing (present := flagsPresent) (blockIndex 288, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 288 < 51 := @Nat.sub_lt_sub_right j.val 339 288 h j.isLt
  let k : Fin 51 := ⟨j.val - 288, hj⟩
  have he : 288 + (j.val - 288) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow288OK k
  unfold RouteRow288Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow288[j.val - 288]?.getD default)
    (blockIndex 288, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 288 (by decide)] using hk)
theorem RouteRow289Valid (j : Fin 339) (h : 289 ≤ j.val) :
    let route := (RouteRow289[j.val - 289]?).getD default
    gluing (present := flagsPresent) (blockIndex 289, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 289 < 50 := @Nat.sub_lt_sub_right j.val 339 289 h j.isLt
  let k : Fin 50 := ⟨j.val - 289, hj⟩
  have he : 289 + (j.val - 289) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow289OK k
  unfold RouteRow289Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow289[j.val - 289]?.getD default)
    (blockIndex 289, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 289 (by decide)] using hk)
theorem RouteRow290Valid (j : Fin 339) (h : 290 ≤ j.val) :
    let route := (RouteRow290[j.val - 290]?).getD default
    gluing (present := flagsPresent) (blockIndex 290, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 290 < 49 := @Nat.sub_lt_sub_right j.val 339 290 h j.isLt
  let k : Fin 49 := ⟨j.val - 290, hj⟩
  have he : 290 + (j.val - 290) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow290OK k
  unfold RouteRow290Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow290[j.val - 290]?.getD default)
    (blockIndex 290, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 290 (by decide)] using hk)
theorem RouteRow291Valid (j : Fin 339) (h : 291 ≤ j.val) :
    let route := (RouteRow291[j.val - 291]?).getD default
    gluing (present := flagsPresent) (blockIndex 291, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 291 < 48 := @Nat.sub_lt_sub_right j.val 339 291 h j.isLt
  let k : Fin 48 := ⟨j.val - 291, hj⟩
  have he : 291 + (j.val - 291) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow291OK k
  unfold RouteRow291Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow291[j.val - 291]?.getD default)
    (blockIndex 291, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 291 (by decide)] using hk)
theorem RouteRow292Valid (j : Fin 339) (h : 292 ≤ j.val) :
    let route := (RouteRow292[j.val - 292]?).getD default
    gluing (present := flagsPresent) (blockIndex 292, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 292 < 47 := @Nat.sub_lt_sub_right j.val 339 292 h j.isLt
  let k : Fin 47 := ⟨j.val - 292, hj⟩
  have he : 292 + (j.val - 292) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow292OK k
  unfold RouteRow292Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow292[j.val - 292]?.getD default)
    (blockIndex 292, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 292 (by decide)] using hk)
theorem RouteRow293Valid (j : Fin 339) (h : 293 ≤ j.val) :
    let route := (RouteRow293[j.val - 293]?).getD default
    gluing (present := flagsPresent) (blockIndex 293, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 293 < 46 := @Nat.sub_lt_sub_right j.val 339 293 h j.isLt
  let k : Fin 46 := ⟨j.val - 293, hj⟩
  have he : 293 + (j.val - 293) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow293OK k
  unfold RouteRow293Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow293[j.val - 293]?.getD default)
    (blockIndex 293, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 293 (by decide)] using hk)
theorem RouteRow294Valid (j : Fin 339) (h : 294 ≤ j.val) :
    let route := (RouteRow294[j.val - 294]?).getD default
    gluing (present := flagsPresent) (blockIndex 294, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 294 < 45 := @Nat.sub_lt_sub_right j.val 339 294 h j.isLt
  let k : Fin 45 := ⟨j.val - 294, hj⟩
  have he : 294 + (j.val - 294) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow294OK k
  unfold RouteRow294Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow294[j.val - 294]?.getD default)
    (blockIndex 294, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 294 (by decide)] using hk)
theorem RouteRow295Valid (j : Fin 339) (h : 295 ≤ j.val) :
    let route := (RouteRow295[j.val - 295]?).getD default
    gluing (present := flagsPresent) (blockIndex 295, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 295 < 44 := @Nat.sub_lt_sub_right j.val 339 295 h j.isLt
  let k : Fin 44 := ⟨j.val - 295, hj⟩
  have he : 295 + (j.val - 295) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow295OK k
  unfold RouteRow295Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow295[j.val - 295]?.getD default)
    (blockIndex 295, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 295 (by decide)] using hk)
theorem RouteRow296Valid (j : Fin 339) (h : 296 ≤ j.val) :
    let route := (RouteRow296[j.val - 296]?).getD default
    gluing (present := flagsPresent) (blockIndex 296, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 296 < 43 := @Nat.sub_lt_sub_right j.val 339 296 h j.isLt
  let k : Fin 43 := ⟨j.val - 296, hj⟩
  have he : 296 + (j.val - 296) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow296OK k
  unfold RouteRow296Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow296[j.val - 296]?.getD default)
    (blockIndex 296, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 296 (by decide)] using hk)
theorem RouteRow297Valid (j : Fin 339) (h : 297 ≤ j.val) :
    let route := (RouteRow297[j.val - 297]?).getD default
    gluing (present := flagsPresent) (blockIndex 297, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 297 < 42 := @Nat.sub_lt_sub_right j.val 339 297 h j.isLt
  let k : Fin 42 := ⟨j.val - 297, hj⟩
  have he : 297 + (j.val - 297) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow297OK k
  unfold RouteRow297Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow297[j.val - 297]?.getD default)
    (blockIndex 297, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 297 (by decide)] using hk)
theorem RouteRow298Valid (j : Fin 339) (h : 298 ≤ j.val) :
    let route := (RouteRow298[j.val - 298]?).getD default
    gluing (present := flagsPresent) (blockIndex 298, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 298 < 41 := @Nat.sub_lt_sub_right j.val 339 298 h j.isLt
  let k : Fin 41 := ⟨j.val - 298, hj⟩
  have he : 298 + (j.val - 298) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow298OK k
  unfold RouteRow298Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow298[j.val - 298]?.getD default)
    (blockIndex 298, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 298 (by decide)] using hk)
theorem RouteRow299Valid (j : Fin 339) (h : 299 ≤ j.val) :
    let route := (RouteRow299[j.val - 299]?).getD default
    gluing (present := flagsPresent) (blockIndex 299, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 299 < 40 := @Nat.sub_lt_sub_right j.val 339 299 h j.isLt
  let k : Fin 40 := ⟨j.val - 299, hj⟩
  have he : 299 + (j.val - 299) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow299OK k
  unfold RouteRow299Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow299[j.val - 299]?.getD default)
    (blockIndex 299, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 299 (by decide)] using hk)
theorem RouteRow300Valid (j : Fin 339) (h : 300 ≤ j.val) :
    let route := (RouteRow300[j.val - 300]?).getD default
    gluing (present := flagsPresent) (blockIndex 300, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 300 < 39 := @Nat.sub_lt_sub_right j.val 339 300 h j.isLt
  let k : Fin 39 := ⟨j.val - 300, hj⟩
  have he : 300 + (j.val - 300) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow300OK k
  unfold RouteRow300Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow300[j.val - 300]?.getD default)
    (blockIndex 300, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 300 (by decide)] using hk)
theorem RouteRow301Valid (j : Fin 339) (h : 301 ≤ j.val) :
    let route := (RouteRow301[j.val - 301]?).getD default
    gluing (present := flagsPresent) (blockIndex 301, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 301 < 38 := @Nat.sub_lt_sub_right j.val 339 301 h j.isLt
  let k : Fin 38 := ⟨j.val - 301, hj⟩
  have he : 301 + (j.val - 301) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow301OK k
  unfold RouteRow301Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow301[j.val - 301]?.getD default)
    (blockIndex 301, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 301 (by decide)] using hk)
theorem RouteRow302Valid (j : Fin 339) (h : 302 ≤ j.val) :
    let route := (RouteRow302[j.val - 302]?).getD default
    gluing (present := flagsPresent) (blockIndex 302, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 302 < 37 := @Nat.sub_lt_sub_right j.val 339 302 h j.isLt
  let k : Fin 37 := ⟨j.val - 302, hj⟩
  have he : 302 + (j.val - 302) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow302OK k
  unfold RouteRow302Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow302[j.val - 302]?.getD default)
    (blockIndex 302, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 302 (by decide)] using hk)
theorem RouteRow303Valid (j : Fin 339) (h : 303 ≤ j.val) :
    let route := (RouteRow303[j.val - 303]?).getD default
    gluing (present := flagsPresent) (blockIndex 303, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 303 < 36 := @Nat.sub_lt_sub_right j.val 339 303 h j.isLt
  let k : Fin 36 := ⟨j.val - 303, hj⟩
  have he : 303 + (j.val - 303) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow303OK k
  unfold RouteRow303Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow303[j.val - 303]?.getD default)
    (blockIndex 303, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 303 (by decide)] using hk)
theorem RouteRow304Valid (j : Fin 339) (h : 304 ≤ j.val) :
    let route := (RouteRow304[j.val - 304]?).getD default
    gluing (present := flagsPresent) (blockIndex 304, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 304 < 35 := @Nat.sub_lt_sub_right j.val 339 304 h j.isLt
  let k : Fin 35 := ⟨j.val - 304, hj⟩
  have he : 304 + (j.val - 304) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow304OK k
  unfold RouteRow304Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow304[j.val - 304]?.getD default)
    (blockIndex 304, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 304 (by decide)] using hk)
theorem RouteRow305Valid (j : Fin 339) (h : 305 ≤ j.val) :
    let route := (RouteRow305[j.val - 305]?).getD default
    gluing (present := flagsPresent) (blockIndex 305, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 305 < 34 := @Nat.sub_lt_sub_right j.val 339 305 h j.isLt
  let k : Fin 34 := ⟨j.val - 305, hj⟩
  have he : 305 + (j.val - 305) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow305OK k
  unfold RouteRow305Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow305[j.val - 305]?.getD default)
    (blockIndex 305, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 305 (by decide)] using hk)
theorem RouteRow306Valid (j : Fin 339) (h : 306 ≤ j.val) :
    let route := (RouteRow306[j.val - 306]?).getD default
    gluing (present := flagsPresent) (blockIndex 306, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 306 < 33 := @Nat.sub_lt_sub_right j.val 339 306 h j.isLt
  let k : Fin 33 := ⟨j.val - 306, hj⟩
  have he : 306 + (j.val - 306) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow306OK k
  unfold RouteRow306Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow306[j.val - 306]?.getD default)
    (blockIndex 306, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 306 (by decide)] using hk)
theorem RouteRow307Valid (j : Fin 339) (h : 307 ≤ j.val) :
    let route := (RouteRow307[j.val - 307]?).getD default
    gluing (present := flagsPresent) (blockIndex 307, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 307 < 32 := @Nat.sub_lt_sub_right j.val 339 307 h j.isLt
  let k : Fin 32 := ⟨j.val - 307, hj⟩
  have he : 307 + (j.val - 307) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow307OK k
  unfold RouteRow307Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow307[j.val - 307]?.getD default)
    (blockIndex 307, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 307 (by decide)] using hk)
theorem RouteRow308Valid (j : Fin 339) (h : 308 ≤ j.val) :
    let route := (RouteRow308[j.val - 308]?).getD default
    gluing (present := flagsPresent) (blockIndex 308, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 308 < 31 := @Nat.sub_lt_sub_right j.val 339 308 h j.isLt
  let k : Fin 31 := ⟨j.val - 308, hj⟩
  have he : 308 + (j.val - 308) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow308OK k
  unfold RouteRow308Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow308[j.val - 308]?.getD default)
    (blockIndex 308, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 308 (by decide)] using hk)
theorem RouteRow309Valid (j : Fin 339) (h : 309 ≤ j.val) :
    let route := (RouteRow309[j.val - 309]?).getD default
    gluing (present := flagsPresent) (blockIndex 309, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 309 < 30 := @Nat.sub_lt_sub_right j.val 339 309 h j.isLt
  let k : Fin 30 := ⟨j.val - 309, hj⟩
  have he : 309 + (j.val - 309) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow309OK k
  unfold RouteRow309Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow309[j.val - 309]?.getD default)
    (blockIndex 309, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 309 (by decide)] using hk)
theorem RouteRow310Valid (j : Fin 339) (h : 310 ≤ j.val) :
    let route := (RouteRow310[j.val - 310]?).getD default
    gluing (present := flagsPresent) (blockIndex 310, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 310 < 29 := @Nat.sub_lt_sub_right j.val 339 310 h j.isLt
  let k : Fin 29 := ⟨j.val - 310, hj⟩
  have he : 310 + (j.val - 310) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow310OK k
  unfold RouteRow310Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow310[j.val - 310]?.getD default)
    (blockIndex 310, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 310 (by decide)] using hk)
theorem RouteRow311Valid (j : Fin 339) (h : 311 ≤ j.val) :
    let route := (RouteRow311[j.val - 311]?).getD default
    gluing (present := flagsPresent) (blockIndex 311, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 311 < 28 := @Nat.sub_lt_sub_right j.val 339 311 h j.isLt
  let k : Fin 28 := ⟨j.val - 311, hj⟩
  have he : 311 + (j.val - 311) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow311OK k
  unfold RouteRow311Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow311[j.val - 311]?.getD default)
    (blockIndex 311, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 311 (by decide)] using hk)
theorem RouteRow312Valid (j : Fin 339) (h : 312 ≤ j.val) :
    let route := (RouteRow312[j.val - 312]?).getD default
    gluing (present := flagsPresent) (blockIndex 312, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 312 < 27 := @Nat.sub_lt_sub_right j.val 339 312 h j.isLt
  let k : Fin 27 := ⟨j.val - 312, hj⟩
  have he : 312 + (j.val - 312) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow312OK k
  unfold RouteRow312Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow312[j.val - 312]?.getD default)
    (blockIndex 312, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 312 (by decide)] using hk)
theorem RouteRow313Valid (j : Fin 339) (h : 313 ≤ j.val) :
    let route := (RouteRow313[j.val - 313]?).getD default
    gluing (present := flagsPresent) (blockIndex 313, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 313 < 26 := @Nat.sub_lt_sub_right j.val 339 313 h j.isLt
  let k : Fin 26 := ⟨j.val - 313, hj⟩
  have he : 313 + (j.val - 313) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow313OK k
  unfold RouteRow313Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow313[j.val - 313]?.getD default)
    (blockIndex 313, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 313 (by decide)] using hk)
theorem RouteRow314Valid (j : Fin 339) (h : 314 ≤ j.val) :
    let route := (RouteRow314[j.val - 314]?).getD default
    gluing (present := flagsPresent) (blockIndex 314, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 314 < 25 := @Nat.sub_lt_sub_right j.val 339 314 h j.isLt
  let k : Fin 25 := ⟨j.val - 314, hj⟩
  have he : 314 + (j.val - 314) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow314OK k
  unfold RouteRow314Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow314[j.val - 314]?.getD default)
    (blockIndex 314, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 314 (by decide)] using hk)
theorem RouteRow315Valid (j : Fin 339) (h : 315 ≤ j.val) :
    let route := (RouteRow315[j.val - 315]?).getD default
    gluing (present := flagsPresent) (blockIndex 315, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 315 < 24 := @Nat.sub_lt_sub_right j.val 339 315 h j.isLt
  let k : Fin 24 := ⟨j.val - 315, hj⟩
  have he : 315 + (j.val - 315) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow315OK k
  unfold RouteRow315Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow315[j.val - 315]?.getD default)
    (blockIndex 315, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 315 (by decide)] using hk)
theorem RouteRow316Valid (j : Fin 339) (h : 316 ≤ j.val) :
    let route := (RouteRow316[j.val - 316]?).getD default
    gluing (present := flagsPresent) (blockIndex 316, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 316 < 23 := @Nat.sub_lt_sub_right j.val 339 316 h j.isLt
  let k : Fin 23 := ⟨j.val - 316, hj⟩
  have he : 316 + (j.val - 316) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow316OK k
  unfold RouteRow316Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow316[j.val - 316]?.getD default)
    (blockIndex 316, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 316 (by decide)] using hk)
theorem RouteRow317Valid (j : Fin 339) (h : 317 ≤ j.val) :
    let route := (RouteRow317[j.val - 317]?).getD default
    gluing (present := flagsPresent) (blockIndex 317, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 317 < 22 := @Nat.sub_lt_sub_right j.val 339 317 h j.isLt
  let k : Fin 22 := ⟨j.val - 317, hj⟩
  have he : 317 + (j.val - 317) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow317OK k
  unfold RouteRow317Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow317[j.val - 317]?.getD default)
    (blockIndex 317, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 317 (by decide)] using hk)
theorem RouteRow318Valid (j : Fin 339) (h : 318 ≤ j.val) :
    let route := (RouteRow318[j.val - 318]?).getD default
    gluing (present := flagsPresent) (blockIndex 318, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 318 < 21 := @Nat.sub_lt_sub_right j.val 339 318 h j.isLt
  let k : Fin 21 := ⟨j.val - 318, hj⟩
  have he : 318 + (j.val - 318) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow318OK k
  unfold RouteRow318Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow318[j.val - 318]?.getD default)
    (blockIndex 318, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 318 (by decide)] using hk)
theorem RouteRow319Valid (j : Fin 339) (h : 319 ≤ j.val) :
    let route := (RouteRow319[j.val - 319]?).getD default
    gluing (present := flagsPresent) (blockIndex 319, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 319 < 20 := @Nat.sub_lt_sub_right j.val 339 319 h j.isLt
  let k : Fin 20 := ⟨j.val - 319, hj⟩
  have he : 319 + (j.val - 319) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow319OK k
  unfold RouteRow319Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow319[j.val - 319]?.getD default)
    (blockIndex 319, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 319 (by decide)] using hk)
theorem RouteRow320Valid (j : Fin 339) (h : 320 ≤ j.val) :
    let route := (RouteRow320[j.val - 320]?).getD default
    gluing (present := flagsPresent) (blockIndex 320, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 320 < 19 := @Nat.sub_lt_sub_right j.val 339 320 h j.isLt
  let k : Fin 19 := ⟨j.val - 320, hj⟩
  have he : 320 + (j.val - 320) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow320OK k
  unfold RouteRow320Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow320[j.val - 320]?.getD default)
    (blockIndex 320, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 320 (by decide)] using hk)
theorem RouteRow321Valid (j : Fin 339) (h : 321 ≤ j.val) :
    let route := (RouteRow321[j.val - 321]?).getD default
    gluing (present := flagsPresent) (blockIndex 321, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 321 < 18 := @Nat.sub_lt_sub_right j.val 339 321 h j.isLt
  let k : Fin 18 := ⟨j.val - 321, hj⟩
  have he : 321 + (j.val - 321) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow321OK k
  unfold RouteRow321Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow321[j.val - 321]?.getD default)
    (blockIndex 321, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 321 (by decide)] using hk)
theorem RouteRow322Valid (j : Fin 339) (h : 322 ≤ j.val) :
    let route := (RouteRow322[j.val - 322]?).getD default
    gluing (present := flagsPresent) (blockIndex 322, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 322 < 17 := @Nat.sub_lt_sub_right j.val 339 322 h j.isLt
  let k : Fin 17 := ⟨j.val - 322, hj⟩
  have he : 322 + (j.val - 322) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow322OK k
  unfold RouteRow322Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow322[j.val - 322]?.getD default)
    (blockIndex 322, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 322 (by decide)] using hk)
theorem RouteRow323Valid (j : Fin 339) (h : 323 ≤ j.val) :
    let route := (RouteRow323[j.val - 323]?).getD default
    gluing (present := flagsPresent) (blockIndex 323, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 323 < 16 := @Nat.sub_lt_sub_right j.val 339 323 h j.isLt
  let k : Fin 16 := ⟨j.val - 323, hj⟩
  have he : 323 + (j.val - 323) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow323OK k
  unfold RouteRow323Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow323[j.val - 323]?.getD default)
    (blockIndex 323, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 323 (by decide)] using hk)
theorem RouteRow324Valid (j : Fin 339) (h : 324 ≤ j.val) :
    let route := (RouteRow324[j.val - 324]?).getD default
    gluing (present := flagsPresent) (blockIndex 324, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 324 < 15 := @Nat.sub_lt_sub_right j.val 339 324 h j.isLt
  let k : Fin 15 := ⟨j.val - 324, hj⟩
  have he : 324 + (j.val - 324) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow324OK k
  unfold RouteRow324Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow324[j.val - 324]?.getD default)
    (blockIndex 324, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 324 (by decide)] using hk)
theorem RouteRow325Valid (j : Fin 339) (h : 325 ≤ j.val) :
    let route := (RouteRow325[j.val - 325]?).getD default
    gluing (present := flagsPresent) (blockIndex 325, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 325 < 14 := @Nat.sub_lt_sub_right j.val 339 325 h j.isLt
  let k : Fin 14 := ⟨j.val - 325, hj⟩
  have he : 325 + (j.val - 325) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow325OK k
  unfold RouteRow325Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow325[j.val - 325]?.getD default)
    (blockIndex 325, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 325 (by decide)] using hk)
theorem RouteRow326Valid (j : Fin 339) (h : 326 ≤ j.val) :
    let route := (RouteRow326[j.val - 326]?).getD default
    gluing (present := flagsPresent) (blockIndex 326, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 326 < 13 := @Nat.sub_lt_sub_right j.val 339 326 h j.isLt
  let k : Fin 13 := ⟨j.val - 326, hj⟩
  have he : 326 + (j.val - 326) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow326OK k
  unfold RouteRow326Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow326[j.val - 326]?.getD default)
    (blockIndex 326, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 326 (by decide)] using hk)
theorem RouteRow327Valid (j : Fin 339) (h : 327 ≤ j.val) :
    let route := (RouteRow327[j.val - 327]?).getD default
    gluing (present := flagsPresent) (blockIndex 327, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 327 < 12 := @Nat.sub_lt_sub_right j.val 339 327 h j.isLt
  let k : Fin 12 := ⟨j.val - 327, hj⟩
  have he : 327 + (j.val - 327) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow327OK k
  unfold RouteRow327Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow327[j.val - 327]?.getD default)
    (blockIndex 327, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 327 (by decide)] using hk)
theorem RouteRow328Valid (j : Fin 339) (h : 328 ≤ j.val) :
    let route := (RouteRow328[j.val - 328]?).getD default
    gluing (present := flagsPresent) (blockIndex 328, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 328 < 11 := @Nat.sub_lt_sub_right j.val 339 328 h j.isLt
  let k : Fin 11 := ⟨j.val - 328, hj⟩
  have he : 328 + (j.val - 328) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow328OK k
  unfold RouteRow328Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow328[j.val - 328]?.getD default)
    (blockIndex 328, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 328 (by decide)] using hk)
theorem RouteRow329Valid (j : Fin 339) (h : 329 ≤ j.val) :
    let route := (RouteRow329[j.val - 329]?).getD default
    gluing (present := flagsPresent) (blockIndex 329, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 329 < 10 := @Nat.sub_lt_sub_right j.val 339 329 h j.isLt
  let k : Fin 10 := ⟨j.val - 329, hj⟩
  have he : 329 + (j.val - 329) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow329OK k
  unfold RouteRow329Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow329[j.val - 329]?.getD default)
    (blockIndex 329, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 329 (by decide)] using hk)
theorem RouteRow330Valid (j : Fin 339) (h : 330 ≤ j.val) :
    let route := (RouteRow330[j.val - 330]?).getD default
    gluing (present := flagsPresent) (blockIndex 330, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 330 < 9 := @Nat.sub_lt_sub_right j.val 339 330 h j.isLt
  let k : Fin 9 := ⟨j.val - 330, hj⟩
  have he : 330 + (j.val - 330) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow330OK k
  unfold RouteRow330Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow330[j.val - 330]?.getD default)
    (blockIndex 330, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 330 (by decide)] using hk)
theorem RouteRow331Valid (j : Fin 339) (h : 331 ≤ j.val) :
    let route := (RouteRow331[j.val - 331]?).getD default
    gluing (present := flagsPresent) (blockIndex 331, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 331 < 8 := @Nat.sub_lt_sub_right j.val 339 331 h j.isLt
  let k : Fin 8 := ⟨j.val - 331, hj⟩
  have he : 331 + (j.val - 331) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow331OK k
  unfold RouteRow331Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow331[j.val - 331]?.getD default)
    (blockIndex 331, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 331 (by decide)] using hk)
theorem RouteRow332Valid (j : Fin 339) (h : 332 ≤ j.val) :
    let route := (RouteRow332[j.val - 332]?).getD default
    gluing (present := flagsPresent) (blockIndex 332, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 332 < 7 := @Nat.sub_lt_sub_right j.val 339 332 h j.isLt
  let k : Fin 7 := ⟨j.val - 332, hj⟩
  have he : 332 + (j.val - 332) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow332OK k
  unfold RouteRow332Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow332[j.val - 332]?.getD default)
    (blockIndex 332, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 332 (by decide)] using hk)
theorem RouteRow333Valid (j : Fin 339) (h : 333 ≤ j.val) :
    let route := (RouteRow333[j.val - 333]?).getD default
    gluing (present := flagsPresent) (blockIndex 333, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 333 < 6 := @Nat.sub_lt_sub_right j.val 339 333 h j.isLt
  let k : Fin 6 := ⟨j.val - 333, hj⟩
  have he : 333 + (j.val - 333) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow333OK k
  unfold RouteRow333Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow333[j.val - 333]?.getD default)
    (blockIndex 333, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 333 (by decide)] using hk)
theorem RouteRow334Valid (j : Fin 339) (h : 334 ≤ j.val) :
    let route := (RouteRow334[j.val - 334]?).getD default
    gluing (present := flagsPresent) (blockIndex 334, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 334 < 5 := @Nat.sub_lt_sub_right j.val 339 334 h j.isLt
  let k : Fin 5 := ⟨j.val - 334, hj⟩
  have he : 334 + (j.val - 334) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow334OK k
  unfold RouteRow334Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow334[j.val - 334]?.getD default)
    (blockIndex 334, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 334 (by decide)] using hk)
theorem RouteRow335Valid (j : Fin 339) (h : 335 ≤ j.val) :
    let route := (RouteRow335[j.val - 335]?).getD default
    gluing (present := flagsPresent) (blockIndex 335, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 335 < 4 := @Nat.sub_lt_sub_right j.val 339 335 h j.isLt
  let k : Fin 4 := ⟨j.val - 335, hj⟩
  have he : 335 + (j.val - 335) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow335OK k
  unfold RouteRow335Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow335[j.val - 335]?.getD default)
    (blockIndex 335, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 335 (by decide)] using hk)
theorem RouteRow336Valid (j : Fin 339) (h : 336 ≤ j.val) :
    let route := (RouteRow336[j.val - 336]?).getD default
    gluing (present := flagsPresent) (blockIndex 336, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 336 < 3 := @Nat.sub_lt_sub_right j.val 339 336 h j.isLt
  let k : Fin 3 := ⟨j.val - 336, hj⟩
  have he : 336 + (j.val - 336) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow336OK k
  unfold RouteRow336Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow336[j.val - 336]?.getD default)
    (blockIndex 336, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 336 (by decide)] using hk)
theorem RouteRow337Valid (j : Fin 339) (h : 337 ≤ j.val) :
    let route := (RouteRow337[j.val - 337]?).getD default
    gluing (present := flagsPresent) (blockIndex 337, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 337 < 2 := @Nat.sub_lt_sub_right j.val 339 337 h j.isLt
  let k : Fin 2 := ⟨j.val - 337, hj⟩
  have he : 337 + (j.val - 337) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow337OK k
  unfold RouteRow337Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow337[j.val - 337]?.getD default)
    (blockIndex 337, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 337 (by decide)] using hk)
theorem RouteRow338Valid (j : Fin 339) (h : 338 ≤ j.val) :
    let route := (RouteRow338[j.val - 338]?).getD default
    gluing (present := flagsPresent) (blockIndex 338, j.cast flagsSize.symm) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 338 < 1 := @Nat.sub_lt_sub_right j.val 339 338 h j.isLt
  let k : Fin 1 := ⟨j.val - 338, hj⟩
  have he : 338 + (j.val - 338) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow338OK k
  unfold RouteRow338Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq)
    32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow338[j.val - 338]?.getD default)
    (blockIndex 338, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 338 (by decide)] using hk)

/-- The full route arrays indexed by flag-pair row. -/
def routesByRow : Array (Array (Route 1)) := #[RouteRow000, RouteRow001, RouteRow002,
    RouteRow003, RouteRow004, RouteRow005, RouteRow006, RouteRow007, RouteRow008, RouteRow009,
    RouteRow010, RouteRow011, RouteRow012, RouteRow013, RouteRow014, RouteRow015, RouteRow016,
    RouteRow017, RouteRow018, RouteRow019, RouteRow020, RouteRow021, RouteRow022, RouteRow023,
    RouteRow024, RouteRow025, RouteRow026, RouteRow027, RouteRow028, RouteRow029, RouteRow030,
    RouteRow031, RouteRow032, RouteRow033, RouteRow034, RouteRow035, RouteRow036, RouteRow037,
    RouteRow038, RouteRow039, RouteRow040, RouteRow041, RouteRow042, RouteRow043, RouteRow044,
    RouteRow045, RouteRow046, RouteRow047, RouteRow048, RouteRow049, RouteRow050, RouteRow051,
    RouteRow052, RouteRow053, RouteRow054, RouteRow055, RouteRow056, RouteRow057, RouteRow058,
    RouteRow059, RouteRow060, RouteRow061, RouteRow062, RouteRow063, RouteRow064, RouteRow065,
    RouteRow066, RouteRow067, RouteRow068, RouteRow069, RouteRow070, RouteRow071, RouteRow072,
    RouteRow073, RouteRow074, RouteRow075, RouteRow076, RouteRow077, RouteRow078, RouteRow079,
    RouteRow080, RouteRow081, RouteRow082, RouteRow083, RouteRow084, RouteRow085, RouteRow086,
    RouteRow087, RouteRow088, RouteRow089, RouteRow090, RouteRow091, RouteRow092, RouteRow093,
    RouteRow094, RouteRow095, RouteRow096, RouteRow097, RouteRow098, RouteRow099, RouteRow100,
    RouteRow101, RouteRow102, RouteRow103, RouteRow104, RouteRow105, RouteRow106, RouteRow107,
    RouteRow108, RouteRow109, RouteRow110, RouteRow111, RouteRow112, RouteRow113, RouteRow114,
    RouteRow115, RouteRow116, RouteRow117, RouteRow118, RouteRow119, RouteRow120, RouteRow121,
    RouteRow122, RouteRow123, RouteRow124, RouteRow125, RouteRow126, RouteRow127, RouteRow128,
    RouteRow129, RouteRow130, RouteRow131, RouteRow132, RouteRow133, RouteRow134, RouteRow135,
    RouteRow136, RouteRow137, RouteRow138, RouteRow139, RouteRow140, RouteRow141, RouteRow142,
    RouteRow143, RouteRow144, RouteRow145, RouteRow146, RouteRow147, RouteRow148, RouteRow149,
    RouteRow150, RouteRow151, RouteRow152, RouteRow153, RouteRow154, RouteRow155, RouteRow156,
    RouteRow157, RouteRow158, RouteRow159, RouteRow160, RouteRow161, RouteRow162, RouteRow163,
    RouteRow164, RouteRow165, RouteRow166, RouteRow167, RouteRow168, RouteRow169, RouteRow170,
    RouteRow171, RouteRow172, RouteRow173, RouteRow174, RouteRow175, RouteRow176, RouteRow177,
    RouteRow178, RouteRow179, RouteRow180, RouteRow181, RouteRow182, RouteRow183, RouteRow184,
    RouteRow185, RouteRow186, RouteRow187, RouteRow188, RouteRow189, RouteRow190, RouteRow191,
    RouteRow192, RouteRow193, RouteRow194, RouteRow195, RouteRow196, RouteRow197, RouteRow198,
    RouteRow199, RouteRow200, RouteRow201, RouteRow202, RouteRow203, RouteRow204, RouteRow205,
    RouteRow206, RouteRow207, RouteRow208, RouteRow209, RouteRow210, RouteRow211, RouteRow212,
    RouteRow213, RouteRow214, RouteRow215, RouteRow216, RouteRow217, RouteRow218, RouteRow219,
    RouteRow220, RouteRow221, RouteRow222, RouteRow223, RouteRow224, RouteRow225, RouteRow226,
    RouteRow227, RouteRow228, RouteRow229, RouteRow230, RouteRow231, RouteRow232, RouteRow233,
    RouteRow234, RouteRow235, RouteRow236, RouteRow237, RouteRow238, RouteRow239, RouteRow240,
    RouteRow241, RouteRow242, RouteRow243, RouteRow244, RouteRow245, RouteRow246, RouteRow247,
    RouteRow248, RouteRow249, RouteRow250, RouteRow251, RouteRow252, RouteRow253, RouteRow254,
    RouteRow255, RouteRow256, RouteRow257, RouteRow258, RouteRow259, RouteRow260, RouteRow261,
    RouteRow262, RouteRow263, RouteRow264, RouteRow265, RouteRow266, RouteRow267, RouteRow268,
    RouteRow269, RouteRow270, RouteRow271, RouteRow272, RouteRow273, RouteRow274, RouteRow275,
    RouteRow276, RouteRow277, RouteRow278, RouteRow279, RouteRow280, RouteRow281, RouteRow282,
    RouteRow283, RouteRow284, RouteRow285, RouteRow286, RouteRow287, RouteRow288, RouteRow289,
    RouteRow290, RouteRow291, RouteRow292, RouteRow293, RouteRow294, RouteRow295, RouteRow296,
    RouteRow297, RouteRow298, RouteRow299, RouteRow300, RouteRow301, RouteRow302, RouteRow303,
    RouteRow304, RouteRow305, RouteRow306, RouteRow307, RouteRow308, RouteRow309, RouteRow310,
    RouteRow311, RouteRow312, RouteRow313, RouteRow314, RouteRow315, RouteRow316, RouteRow317,
    RouteRow318, RouteRow319, RouteRow320, RouteRow321, RouteRow322, RouteRow323, RouteRow324,
    RouteRow325, RouteRow326, RouteRow327, RouteRow328, RouteRow329, RouteRow330, RouteRow331,
    RouteRow332, RouteRow333, RouteRow334, RouteRow335, RouteRow336, RouteRow337, RouteRow338]

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 339) : Route 1 :=
  ((routesByRow[i.val]?.getD #[])[j.val - i.val]?) |>.getD default

/-- The representative computed by following the selected flag-pair route. -/
def representativeAt (i j : Fin 339) : Representative block root flagsPresent :=
  pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)

/-- The representative validity condition for an upper-triangular cell. -/
abbrev upperRouteOK (i j : Fin 339) : Prop :=
  gluing (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm) =
    some (representativeAt i j).keys

private theorem indexedRow (i j : Fin 339) (index : ℕ) (row : Array (Route 1))
    (h : i.val ≤ j.val) (valid : index ≤ j.val →
      gluing (present := flagsPresent) (blockIndex index, j.cast flagsSize.symm) =
        some (pagedRepresentative 32 representativePages fallbackRepresentative
          (row[j.val - index]?.getD default)).keys)
    (hi : i.val = index) (hr : routesByRow[index]?.getD #[] = row) : upperRouteOK i j := by
  have hi' : i.cast flagsSize.symm = blockIndex index := by
    exact Fin.ext ((Fin.val_cast flagsSize.symm i).trans
      (hi.trans (blockIndex_value index (hi ▸ i.isLt)).symm))
  unfold upperRouteOK representativeAt routeAt
  rw [hi, hr, hi']
  exact valid (hi ▸ h)

theorem rowsPart0 (i : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (0 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (0 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 0 _ h (RouteRow000Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 1 _ h (RouteRow001Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 2 _ h (RouteRow002Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 3 _ h (RouteRow003Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 4 _ h (RouteRow004Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 5 _ h (RouteRow005Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 6 _ h (RouteRow006Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 7 _ h (RouteRow007Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 8 _ h (RouteRow008Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 9 _ h (RouteRow009Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 10 _ h (RouteRow010Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 11 _ h (RouteRow011Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 12 _ h (RouteRow012Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 13 _ h (RouteRow013Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 14 _ h (RouteRow014Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 15 _ h (RouteRow015Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart1 (i : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (1 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (1 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 16 _ h (RouteRow016Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 17 _ h (RouteRow017Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 18 _ h (RouteRow018Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 19 _ h (RouteRow019Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 20 _ h (RouteRow020Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 21 _ h (RouteRow021Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 22 _ h (RouteRow022Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 23 _ h (RouteRow023Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 24 _ h (RouteRow024Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 25 _ h (RouteRow025Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 26 _ h (RouteRow026Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 27 _ h (RouteRow027Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 28 _ h (RouteRow028Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 29 _ h (RouteRow029Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 30 _ h (RouteRow030Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 31 _ h (RouteRow031Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart2 (i : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (2 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (2 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 32 _ h (RouteRow032Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 33 _ h (RouteRow033Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 34 _ h (RouteRow034Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 35 _ h (RouteRow035Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 36 _ h (RouteRow036Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 37 _ h (RouteRow037Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 38 _ h (RouteRow038Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 39 _ h (RouteRow039Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 40 _ h (RouteRow040Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 41 _ h (RouteRow041Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 42 _ h (RouteRow042Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 43 _ h (RouteRow043Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 44 _ h (RouteRow044Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 45 _ h (RouteRow045Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 46 _ h (RouteRow046Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 47 _ h (RouteRow047Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart3 (i : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (3 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (3 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 48 _ h (RouteRow048Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 49 _ h (RouteRow049Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 50 _ h (RouteRow050Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 51 _ h (RouteRow051Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 52 _ h (RouteRow052Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 53 _ h (RouteRow053Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 54 _ h (RouteRow054Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 55 _ h (RouteRow055Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 56 _ h (RouteRow056Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 57 _ h (RouteRow057Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 58 _ h (RouteRow058Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 59 _ h (RouteRow059Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 60 _ h (RouteRow060Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 61 _ h (RouteRow061Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 62 _ h (RouteRow062Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 63 _ h (RouteRow063Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart4 (i : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (4 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (4 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 64 _ h (RouteRow064Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 65 _ h (RouteRow065Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 66 _ h (RouteRow066Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 67 _ h (RouteRow067Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 68 _ h (RouteRow068Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 69 _ h (RouteRow069Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 70 _ h (RouteRow070Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 71 _ h (RouteRow071Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 72 _ h (RouteRow072Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 73 _ h (RouteRow073Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 74 _ h (RouteRow074Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 75 _ h (RouteRow075Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 76 _ h (RouteRow076Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 77 _ h (RouteRow077Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 78 _ h (RouteRow078Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 79 _ h (RouteRow079Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart5 (i : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (5 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (5 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 80 _ h (RouteRow080Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 81 _ h (RouteRow081Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 82 _ h (RouteRow082Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 83 _ h (RouteRow083Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 84 _ h (RouteRow084Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 85 _ h (RouteRow085Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 86 _ h (RouteRow086Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 87 _ h (RouteRow087Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 88 _ h (RouteRow088Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 89 _ h (RouteRow089Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 90 _ h (RouteRow090Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 91 _ h (RouteRow091Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 92 _ h (RouteRow092Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 93 _ h (RouteRow093Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 94 _ h (RouteRow094Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 95 _ h (RouteRow095Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart6 (i : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (6 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (6 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 96 _ h (RouteRow096Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 97 _ h (RouteRow097Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 98 _ h (RouteRow098Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 99 _ h (RouteRow099Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 100 _ h (RouteRow100Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 101 _ h (RouteRow101Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 102 _ h (RouteRow102Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 103 _ h (RouteRow103Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 104 _ h (RouteRow104Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 105 _ h (RouteRow105Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 106 _ h (RouteRow106Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 107 _ h (RouteRow107Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 108 _ h (RouteRow108Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 109 _ h (RouteRow109Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 110 _ h (RouteRow110Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 111 _ h (RouteRow111Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart7 (i : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (7 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (7 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 112 _ h (RouteRow112Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 113 _ h (RouteRow113Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 114 _ h (RouteRow114Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 115 _ h (RouteRow115Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 116 _ h (RouteRow116Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 117 _ h (RouteRow117Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 118 _ h (RouteRow118Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 119 _ h (RouteRow119Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 120 _ h (RouteRow120Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 121 _ h (RouteRow121Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 122 _ h (RouteRow122Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 123 _ h (RouteRow123Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 124 _ h (RouteRow124Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 125 _ h (RouteRow125Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 126 _ h (RouteRow126Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 127 _ h (RouteRow127Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart8 (i : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (8 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (8 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 128 _ h (RouteRow128Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 129 _ h (RouteRow129Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 130 _ h (RouteRow130Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 131 _ h (RouteRow131Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 132 _ h (RouteRow132Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 133 _ h (RouteRow133Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 134 _ h (RouteRow134Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 135 _ h (RouteRow135Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 136 _ h (RouteRow136Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 137 _ h (RouteRow137Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 138 _ h (RouteRow138Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 139 _ h (RouteRow139Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 140 _ h (RouteRow140Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 141 _ h (RouteRow141Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 142 _ h (RouteRow142Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 143 _ h (RouteRow143Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart9 (i : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (9 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (9 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 144 _ h (RouteRow144Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 145 _ h (RouteRow145Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 146 _ h (RouteRow146Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 147 _ h (RouteRow147Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 148 _ h (RouteRow148Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 149 _ h (RouteRow149Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 150 _ h (RouteRow150Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 151 _ h (RouteRow151Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 152 _ h (RouteRow152Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 153 _ h (RouteRow153Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 154 _ h (RouteRow154Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 155 _ h (RouteRow155Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 156 _ h (RouteRow156Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 157 _ h (RouteRow157Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 158 _ h (RouteRow158Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 159 _ h (RouteRow159Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart10 (i : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (10 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (10 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 160 _ h (RouteRow160Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 161 _ h (RouteRow161Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 162 _ h (RouteRow162Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 163 _ h (RouteRow163Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 164 _ h (RouteRow164Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 165 _ h (RouteRow165Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 166 _ h (RouteRow166Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 167 _ h (RouteRow167Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 168 _ h (RouteRow168Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 169 _ h (RouteRow169Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 170 _ h (RouteRow170Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 171 _ h (RouteRow171Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 172 _ h (RouteRow172Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 173 _ h (RouteRow173Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 174 _ h (RouteRow174Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 175 _ h (RouteRow175Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart11 (i : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (11 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (11 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 176 _ h (RouteRow176Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 177 _ h (RouteRow177Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 178 _ h (RouteRow178Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 179 _ h (RouteRow179Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 180 _ h (RouteRow180Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 181 _ h (RouteRow181Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 182 _ h (RouteRow182Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 183 _ h (RouteRow183Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 184 _ h (RouteRow184Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 185 _ h (RouteRow185Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 186 _ h (RouteRow186Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 187 _ h (RouteRow187Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 188 _ h (RouteRow188Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 189 _ h (RouteRow189Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 190 _ h (RouteRow190Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 191 _ h (RouteRow191Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart12 (i : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (12 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (12 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 192 _ h (RouteRow192Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 193 _ h (RouteRow193Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 194 _ h (RouteRow194Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 195 _ h (RouteRow195Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 196 _ h (RouteRow196Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 197 _ h (RouteRow197Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 198 _ h (RouteRow198Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 199 _ h (RouteRow199Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 200 _ h (RouteRow200Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 201 _ h (RouteRow201Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 202 _ h (RouteRow202Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 203 _ h (RouteRow203Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 204 _ h (RouteRow204Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 205 _ h (RouteRow205Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 206 _ h (RouteRow206Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 207 _ h (RouteRow207Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart13 (i : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (13 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (13 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 208 _ h (RouteRow208Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 209 _ h (RouteRow209Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 210 _ h (RouteRow210Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 211 _ h (RouteRow211Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 212 _ h (RouteRow212Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 213 _ h (RouteRow213Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 214 _ h (RouteRow214Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 215 _ h (RouteRow215Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 216 _ h (RouteRow216Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 217 _ h (RouteRow217Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 218 _ h (RouteRow218Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 219 _ h (RouteRow219Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 220 _ h (RouteRow220Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 221 _ h (RouteRow221Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 222 _ h (RouteRow222Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 223 _ h (RouteRow223Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart14 (i : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (14 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (14 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 224 _ h (RouteRow224Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 225 _ h (RouteRow225Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 226 _ h (RouteRow226Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 227 _ h (RouteRow227Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 228 _ h (RouteRow228Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 229 _ h (RouteRow229Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 230 _ h (RouteRow230Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 231 _ h (RouteRow231Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 232 _ h (RouteRow232Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 233 _ h (RouteRow233Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 234 _ h (RouteRow234Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 235 _ h (RouteRow235Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 236 _ h (RouteRow236Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 237 _ h (RouteRow237Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 238 _ h (RouteRow238Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 239 _ h (RouteRow239Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart15 (i : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (15 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (15 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 240 _ h (RouteRow240Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 241 _ h (RouteRow241Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 242 _ h (RouteRow242Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 243 _ h (RouteRow243Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 244 _ h (RouteRow244Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 245 _ h (RouteRow245Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 246 _ h (RouteRow246Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 247 _ h (RouteRow247Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 248 _ h (RouteRow248Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 249 _ h (RouteRow249Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 250 _ h (RouteRow250Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 251 _ h (RouteRow251Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 252 _ h (RouteRow252Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 253 _ h (RouteRow253Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 254 _ h (RouteRow254Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 255 _ h (RouteRow255Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart16 (i : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (16 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (16 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 256 _ h (RouteRow256Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 257 _ h (RouteRow257Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 258 _ h (RouteRow258Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 259 _ h (RouteRow259Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 260 _ h (RouteRow260Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 261 _ h (RouteRow261Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 262 _ h (RouteRow262Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 263 _ h (RouteRow263Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 264 _ h (RouteRow264Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 265 _ h (RouteRow265Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 266 _ h (RouteRow266Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 267 _ h (RouteRow267Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 268 _ h (RouteRow268Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 269 _ h (RouteRow269Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 270 _ h (RouteRow270Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 271 _ h (RouteRow271Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart17 (i : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (17 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (17 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 272 _ h (RouteRow272Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 273 _ h (RouteRow273Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 274 _ h (RouteRow274Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 275 _ h (RouteRow275Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 276 _ h (RouteRow276Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 277 _ h (RouteRow277Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 278 _ h (RouteRow278Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 279 _ h (RouteRow279Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 280 _ h (RouteRow280Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 281 _ h (RouteRow281Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 282 _ h (RouteRow282Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 283 _ h (RouteRow283Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 284 _ h (RouteRow284Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 285 _ h (RouteRow285Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 286 _ h (RouteRow286Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 287 _ h (RouteRow287Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart18 (i : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (18 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (18 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 288 _ h (RouteRow288Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 289 _ h (RouteRow289Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 290 _ h (RouteRow290Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 291 _ h (RouteRow291Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 292 _ h (RouteRow292Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 293 _ h (RouteRow293Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 294 _ h (RouteRow294Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 295 _ h (RouteRow295Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 296 _ h (RouteRow296Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 297 _ h (RouteRow297Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 298 _ h (RouteRow298Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 299 _ h (RouteRow299Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 300 _ h (RouteRow300Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 301 _ h (RouteRow301Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 302 _ h (RouteRow302Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 303 _ h (RouteRow303Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart19 (i : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (19 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (19 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 304 _ h (RouteRow304Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 305 _ h (RouteRow305Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 306 _ h (RouteRow306Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 307 _ h (RouteRow307Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 308 _ h (RouteRow308Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 309 _ h (RouteRow309Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 310 _ h (RouteRow310Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 311 _ h (RouteRow311Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 312 _ h (RouteRow312Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 313 _ h (RouteRow313Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 314 _ h (RouteRow314Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 315 _ h (RouteRow315Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 316 _ h (RouteRow316Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 317 _ h (RouteRow317Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 318 _ h (RouteRow318Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 319 _ h (RouteRow319Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart20 (i : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (20 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (20 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 320 _ h (RouteRow320Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 321 _ h (RouteRow321Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 322 _ h (RouteRow322Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 323 _ h (RouteRow323Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 324 _ h (RouteRow324Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 325 _ h (RouteRow325Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 326 _ h (RouteRow326Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 327 _ h (RouteRow327Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 328 _ h (RouteRow328Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 329 _ h (RouteRow329Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 330 _ h (RouteRow330Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 331 _ h (RouteRow331Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 332 _ h (RouteRow332Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 333 _ h (RouteRow333Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 334 _ h (RouteRow334Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 335 _ h (RouteRow335Valid j) (by checked_rfl) (by checked_rfl)
theorem rowsPart21 (i : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16))))
    (j : Fin 339) (h : (indexFromSlice (21 : Fin ((339 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (21 : Fin ((339 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ _ 336 _ h (RouteRow336Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 337 _ h (RouteRow337Valid j) (by checked_rfl) (by checked_rfl)
  · exact indexedRow _ _ 338 _ h (RouteRow338Valid j) (by checked_rfl) (by checked_rfl)

theorem routesOK : ∀ i j : Fin 339, i ≤ j → upperRouteOK i j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact fun i j h => rowsPart0 i j h
  · exact fun i j h => rowsPart1 i j h
  · exact fun i j h => rowsPart2 i j h
  · exact fun i j h => rowsPart3 i j h
  · exact fun i j h => rowsPart4 i j h
  · exact fun i j h => rowsPart5 i j h
  · exact fun i j h => rowsPart6 i j h
  · exact fun i j h => rowsPart7 i j h
  · exact fun i j h => rowsPart8 i j h
  · exact fun i j h => rowsPart9 i j h
  · exact fun i j h => rowsPart10 i j h
  · exact fun i j h => rowsPart11 i j h
  · exact fun i j h => rowsPart12 i j h
  · exact fun i j h => rowsPart13 i j h
  · exact fun i j h => rowsPart14 i j h
  · exact fun i j h => rowsPart15 i j h
  · exact fun i j h => rowsPart16 i j h
  · exact fun i j h => rowsPart17 i j h
  · exact fun i j h => rowsPart18 i j h
  · exact fun i j h => rowsPart19 i j h
  · exact fun i j h => rowsPart20 i j h
  · exact fun i j h => rowsPart21 i j h

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 339) : List PatternKey := (representativeAt i j).keys

theorem keys_eq (i j : Fin 339) (h : i ≤ j) :
    gluing (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm) =
      some (keys i j) :=
  routesOK i j h

end EN.Certificate.ReplayFlagActions.Block345
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block345 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block345

open EN.Certificate.ReplayGluingRows.Block345 (flagsSize)



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block345.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block345.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block345.keys (i.cast flagsSize) (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block345.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) := by
  have checked := EN.Certificate.ReplayFlagActions.Block345.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- Read the checked rational entry at indices of the block's flag list. -/
noncomputable def matrixAtFlags (i j : Fin block.flags.size) : ℚ :=
  EN.Certificate.ReplaySquareRows.Block345.matrixQ (i.cast flagsSize) (j.cast flagsSize)

theorem matrixAtFlags_eq (i j : Fin block.flags.size) :
    matrixAtFlags i j = replaySquareCoefficient block i.val j.val :=
  VerifiedFlagAction.matrixAtFlags_eq_of_size flagsSize
    EN.Certificate.ReplaySquareRows.Block345.matrixQ
    (replaySquareCoefficient block) EN.Certificate.ReplaySquareRows.Block345.matrixQ_eq i j

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    matrixAtFlags (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    matrixAtFlags_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms matrixAtFlags
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ 339) : ReplayTerms :=
  replayBlockTermsSlice ReplaySquareRows.Block345.matrixQ (reflectUpperKeys
    ReplayFlagActions.Block345.keys) start count h

theorem terms_numeric : terms =
    replayBlockTerms ReplaySquareRows.Block345.matrixQ
      (reflectUpperKeys ReplayFlagActions.Block345.keys) :=
  VerifiedFlagAction.replayBlockTerms_cast flagsSize
    ReplaySquareRows.Block345.matrixQ
    ReplayFlagActions.Block345.keys

theorem termSlice_full : termSlice 0 339 (by decide) = terms := by
  rw [terms_numeric]
  exact replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ 339) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block345
end
end
