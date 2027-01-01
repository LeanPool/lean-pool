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

/-! Check route validity for rows 64 through 127 in block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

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

end EN.Certificate.ReplayFlagActions.Block345
end
