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

/-! Check route validity for rows 128 through 191 in block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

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

end EN.Certificate.ReplayFlagActions.Block345
end
