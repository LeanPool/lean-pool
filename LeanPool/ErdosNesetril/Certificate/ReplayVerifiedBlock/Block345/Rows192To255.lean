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

/-! Check route validity for rows 192 through 255 in block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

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

end EN.Certificate.ReplayFlagActions.Block345
end
