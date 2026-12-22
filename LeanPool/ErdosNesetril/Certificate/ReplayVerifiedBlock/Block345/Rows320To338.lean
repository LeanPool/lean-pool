/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block345.RouteIndex

/-! Check route validity for rows 320 through 338 in block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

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

end EN.Certificate.ReplayFlagActions.Block345
end
