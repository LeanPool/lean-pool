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

/-! Check route validity for rows 256 through 319 in block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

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

end EN.Certificate.ReplayFlagActions.Block345
end
