/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block339.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block339.Routes000
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitPairRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block339Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block339.PageCoordinates

/-! Check gluing witnesses and assemble the verified table for block 339. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block339.Rows -/
section

/- EN.Certificate.ReplayFlagActions.Block339.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block339



open EN.Certificate.ReplayGluingRows.Block339 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 302) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 302) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 0, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 302 := @Nat.sub_lt_sub_right j.val 302 0 h j.isLt
  let k : Fin 302 := ⟨j.val - 0, hj⟩
  have he : 0 + (j.val - 0) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow000OK k
  unfold RouteRow000Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow000[j.val - 0]?.getD default)
    (packedImage 1 RouteRow000Reversals (j.val - 0) == 1)
    (blockIndex 0, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 0 (by decide)] using hk)
theorem RouteRow002Valid (j : Fin 302) (h : 2 ≤ j.val) :
    let route := (RouteRow002[j.val - 2]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 2, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 2 < 300 := @Nat.sub_lt_sub_right j.val 302 2 h j.isLt
  let k : Fin 300 := ⟨j.val - 2, hj⟩
  have he : 2 + (j.val - 2) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow002OK k
  unfold RouteRow002Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow002[j.val - 2]?.getD default)
    (packedImage 1 RouteRow002Reversals (j.val - 2) == 1)
    (blockIndex 2, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 2 (by decide)] using hk)
theorem RouteRow003Valid (j : Fin 302) (h : 3 ≤ j.val) :
    let route := (RouteRow003[j.val - 3]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 3, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 3 < 299 := @Nat.sub_lt_sub_right j.val 302 3 h j.isLt
  let k : Fin 299 := ⟨j.val - 3, hj⟩
  have he : 3 + (j.val - 3) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow003OK k
  unfold RouteRow003Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow003[j.val - 3]?.getD default)
    (packedImage 1 RouteRow003Reversals (j.val - 3) == 1)
    (blockIndex 3, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 3 (by decide)] using hk)
theorem RouteRow004Valid (j : Fin 302) (h : 4 ≤ j.val) :
    let route := (RouteRow004[j.val - 4]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 4, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 4 < 298 := @Nat.sub_lt_sub_right j.val 302 4 h j.isLt
  let k : Fin 298 := ⟨j.val - 4, hj⟩
  have he : 4 + (j.val - 4) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow004OK k
  unfold RouteRow004Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow004[j.val - 4]?.getD default)
    (packedImage 1 RouteRow004Reversals (j.val - 4) == 1)
    (blockIndex 4, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 4 (by decide)] using hk)
theorem RouteRow006Valid (j : Fin 302) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 6, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 296 := @Nat.sub_lt_sub_right j.val 302 6 h j.isLt
  let k : Fin 296 := ⟨j.val - 6, hj⟩
  have he : 6 + (j.val - 6) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow006[j.val - 6]?.getD default)
    (packedImage 1 RouteRow006Reversals (j.val - 6) == 1)
    (blockIndex 6, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 6 (by decide)] using hk)
theorem RouteRow007Valid (j : Fin 302) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 7, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 295 := @Nat.sub_lt_sub_right j.val 302 7 h j.isLt
  let k : Fin 295 := ⟨j.val - 7, hj⟩
  have he : 7 + (j.val - 7) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow007[j.val - 7]?.getD default)
    (packedImage 1 RouteRow007Reversals (j.val - 7) == 1)
    (blockIndex 7, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 7 (by decide)] using hk)
theorem RouteRow010Valid (j : Fin 302) (h : 10 ≤ j.val) :
    let route := (RouteRow010[j.val - 10]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 10, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 10 < 292 := @Nat.sub_lt_sub_right j.val 302 10 h j.isLt
  let k : Fin 292 := ⟨j.val - 10, hj⟩
  have he : 10 + (j.val - 10) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow010OK k
  unfold RouteRow010Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow010[j.val - 10]?.getD default)
    (packedImage 1 RouteRow010Reversals (j.val - 10) == 1)
    (blockIndex 10, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 10 (by decide)] using hk)
theorem RouteRow011Valid (j : Fin 302) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 11, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 291 := @Nat.sub_lt_sub_right j.val 302 11 h j.isLt
  let k : Fin 291 := ⟨j.val - 11, hj⟩
  have he : 11 + (j.val - 11) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow011OK k
  unfold RouteRow011Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow011[j.val - 11]?.getD default)
    (packedImage 1 RouteRow011Reversals (j.val - 11) == 1)
    (blockIndex 11, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 11 (by decide)] using hk)
theorem RouteRow012Valid (j : Fin 302) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 12, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 290 := @Nat.sub_lt_sub_right j.val 302 12 h j.isLt
  let k : Fin 290 := ⟨j.val - 12, hj⟩
  have he : 12 + (j.val - 12) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow012OK k
  unfold RouteRow012Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow012[j.val - 12]?.getD default)
    (packedImage 1 RouteRow012Reversals (j.val - 12) == 1)
    (blockIndex 12, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 12 (by decide)] using hk)
theorem RouteRow013Valid (j : Fin 302) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 13, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 289 := @Nat.sub_lt_sub_right j.val 302 13 h j.isLt
  let k : Fin 289 := ⟨j.val - 13, hj⟩
  have he : 13 + (j.val - 13) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow013OK k
  unfold RouteRow013Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow013[j.val - 13]?.getD default)
    (packedImage 1 RouteRow013Reversals (j.val - 13) == 1)
    (blockIndex 13, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 13 (by decide)] using hk)
theorem RouteRow014Valid (j : Fin 302) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 14, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 288 := @Nat.sub_lt_sub_right j.val 302 14 h j.isLt
  let k : Fin 288 := ⟨j.val - 14, hj⟩
  have he : 14 + (j.val - 14) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow014OK k
  unfold RouteRow014Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow014[j.val - 14]?.getD default)
    (packedImage 1 RouteRow014Reversals (j.val - 14) == 1)
    (blockIndex 14, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 14 (by decide)] using hk)
theorem RouteRow015Valid (j : Fin 302) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 15, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 287 := @Nat.sub_lt_sub_right j.val 302 15 h j.isLt
  let k : Fin 287 := ⟨j.val - 15, hj⟩
  have he : 15 + (j.val - 15) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow015OK k
  unfold RouteRow015Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow015[j.val - 15]?.getD default)
    (packedImage 1 RouteRow015Reversals (j.val - 15) == 1)
    (blockIndex 15, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 15 (by decide)] using hk)
theorem RouteRow016Valid (j : Fin 302) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 16, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 286 := @Nat.sub_lt_sub_right j.val 302 16 h j.isLt
  let k : Fin 286 := ⟨j.val - 16, hj⟩
  have he : 16 + (j.val - 16) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow016OK k
  unfold RouteRow016Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow016[j.val - 16]?.getD default)
    (packedImage 1 RouteRow016Reversals (j.val - 16) == 1)
    (blockIndex 16, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 16 (by decide)] using hk)
theorem RouteRow019Valid (j : Fin 302) (h : 19 ≤ j.val) :
    let route := (RouteRow019[j.val - 19]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 19, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 19 < 283 := @Nat.sub_lt_sub_right j.val 302 19 h j.isLt
  let k : Fin 283 := ⟨j.val - 19, hj⟩
  have he : 19 + (j.val - 19) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow019OK k
  unfold RouteRow019Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow019[j.val - 19]?.getD default)
    (packedImage 1 RouteRow019Reversals (j.val - 19) == 1)
    (blockIndex 19, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 19 (by decide)] using hk)
theorem RouteRow020Valid (j : Fin 302) (h : 20 ≤ j.val) :
    let route := (RouteRow020[j.val - 20]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 20, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 20 < 282 := @Nat.sub_lt_sub_right j.val 302 20 h j.isLt
  let k : Fin 282 := ⟨j.val - 20, hj⟩
  have he : 20 + (j.val - 20) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow020OK k
  unfold RouteRow020Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow020[j.val - 20]?.getD default)
    (packedImage 1 RouteRow020Reversals (j.val - 20) == 1)
    (blockIndex 20, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 20 (by decide)] using hk)
theorem RouteRow021Valid (j : Fin 302) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 21, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 281 := @Nat.sub_lt_sub_right j.val 302 21 h j.isLt
  let k : Fin 281 := ⟨j.val - 21, hj⟩
  have he : 21 + (j.val - 21) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow021OK k
  unfold RouteRow021Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow021[j.val - 21]?.getD default)
    (packedImage 1 RouteRow021Reversals (j.val - 21) == 1)
    (blockIndex 21, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 21 (by decide)] using hk)
theorem RouteRow022Valid (j : Fin 302) (h : 22 ≤ j.val) :
    let route := (RouteRow022[j.val - 22]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 22, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 22 < 280 := @Nat.sub_lt_sub_right j.val 302 22 h j.isLt
  let k : Fin 280 := ⟨j.val - 22, hj⟩
  have he : 22 + (j.val - 22) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow022OK k
  unfold RouteRow022Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow022[j.val - 22]?.getD default)
    (packedImage 1 RouteRow022Reversals (j.val - 22) == 1)
    (blockIndex 22, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 22 (by decide)] using hk)
theorem RouteRow023Valid (j : Fin 302) (h : 23 ≤ j.val) :
    let route := (RouteRow023[j.val - 23]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 23, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 23 < 279 := @Nat.sub_lt_sub_right j.val 302 23 h j.isLt
  let k : Fin 279 := ⟨j.val - 23, hj⟩
  have he : 23 + (j.val - 23) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow023OK k
  unfold RouteRow023Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow023[j.val - 23]?.getD default)
    (packedImage 1 RouteRow023Reversals (j.val - 23) == 1)
    (blockIndex 23, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 23 (by decide)] using hk)
theorem RouteRow024Valid (j : Fin 302) (h : 24 ≤ j.val) :
    let route := (RouteRow024[j.val - 24]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 24, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 24 < 278 := @Nat.sub_lt_sub_right j.val 302 24 h j.isLt
  let k : Fin 278 := ⟨j.val - 24, hj⟩
  have he : 24 + (j.val - 24) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow024OK k
  unfold RouteRow024Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow024[j.val - 24]?.getD default)
    (packedImage 1 RouteRow024Reversals (j.val - 24) == 1)
    (blockIndex 24, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 24 (by decide)] using hk)
theorem RouteRow025Valid (j : Fin 302) (h : 25 ≤ j.val) :
    let route := (RouteRow025[j.val - 25]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 25, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 25 < 277 := @Nat.sub_lt_sub_right j.val 302 25 h j.isLt
  let k : Fin 277 := ⟨j.val - 25, hj⟩
  have he : 25 + (j.val - 25) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow025OK k
  unfold RouteRow025Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow025[j.val - 25]?.getD default)
    (packedImage 1 RouteRow025Reversals (j.val - 25) == 1)
    (blockIndex 25, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 25 (by decide)] using hk)
theorem RouteRow026Valid (j : Fin 302) (h : 26 ≤ j.val) :
    let route := (RouteRow026[j.val - 26]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 26, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 26 < 276 := @Nat.sub_lt_sub_right j.val 302 26 h j.isLt
  let k : Fin 276 := ⟨j.val - 26, hj⟩
  have he : 26 + (j.val - 26) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow026OK k
  unfold RouteRow026Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow026[j.val - 26]?.getD default)
    (packedImage 1 RouteRow026Reversals (j.val - 26) == 1)
    (blockIndex 26, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 26 (by decide)] using hk)
theorem RouteRow027Valid (j : Fin 302) (h : 27 ≤ j.val) :
    let route := (RouteRow027[j.val - 27]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 27, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 27 < 275 := @Nat.sub_lt_sub_right j.val 302 27 h j.isLt
  let k : Fin 275 := ⟨j.val - 27, hj⟩
  have he : 27 + (j.val - 27) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow027OK k
  unfold RouteRow027Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow027[j.val - 27]?.getD default)
    (packedImage 1 RouteRow027Reversals (j.val - 27) == 1)
    (blockIndex 27, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 27 (by decide)] using hk)
theorem RouteRow028Valid (j : Fin 302) (h : 28 ≤ j.val) :
    let route := (RouteRow028[j.val - 28]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 28, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 28 < 274 := @Nat.sub_lt_sub_right j.val 302 28 h j.isLt
  let k : Fin 274 := ⟨j.val - 28, hj⟩
  have he : 28 + (j.val - 28) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow028OK k
  unfold RouteRow028Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow028[j.val - 28]?.getD default)
    (packedImage 1 RouteRow028Reversals (j.val - 28) == 1)
    (blockIndex 28, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 28 (by decide)] using hk)
theorem RouteRow029Valid (j : Fin 302) (h : 29 ≤ j.val) :
    let route := (RouteRow029[j.val - 29]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 29, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 29 < 273 := @Nat.sub_lt_sub_right j.val 302 29 h j.isLt
  let k : Fin 273 := ⟨j.val - 29, hj⟩
  have he : 29 + (j.val - 29) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow029OK k
  unfold RouteRow029Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow029[j.val - 29]?.getD default)
    (packedImage 1 RouteRow029Reversals (j.val - 29) == 1)
    (blockIndex 29, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 29 (by decide)] using hk)
theorem RouteRow030Valid (j : Fin 302) (h : 30 ≤ j.val) :
    let route := (RouteRow030[j.val - 30]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 30, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 30 < 272 := @Nat.sub_lt_sub_right j.val 302 30 h j.isLt
  let k : Fin 272 := ⟨j.val - 30, hj⟩
  have he : 30 + (j.val - 30) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow030OK k
  unfold RouteRow030Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow030[j.val - 30]?.getD default)
    (packedImage 1 RouteRow030Reversals (j.val - 30) == 1)
    (blockIndex 30, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 30 (by decide)] using hk)
theorem RouteRow031Valid (j : Fin 302) (h : 31 ≤ j.val) :
    let route := (RouteRow031[j.val - 31]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 31, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 31 < 271 := @Nat.sub_lt_sub_right j.val 302 31 h j.isLt
  let k : Fin 271 := ⟨j.val - 31, hj⟩
  have he : 31 + (j.val - 31) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow031OK k
  unfold RouteRow031Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow031[j.val - 31]?.getD default)
    (packedImage 1 RouteRow031Reversals (j.val - 31) == 1)
    (blockIndex 31, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 31 (by decide)] using hk)
theorem RouteRow032Valid (j : Fin 302) (h : 32 ≤ j.val) :
    let route := (RouteRow032[j.val - 32]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 32, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 32 < 270 := @Nat.sub_lt_sub_right j.val 302 32 h j.isLt
  let k : Fin 270 := ⟨j.val - 32, hj⟩
  have he : 32 + (j.val - 32) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow032OK k
  unfold RouteRow032Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow032[j.val - 32]?.getD default)
    (packedImage 1 RouteRow032Reversals (j.val - 32) == 1)
    (blockIndex 32, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 32 (by decide)] using hk)
theorem RouteRow033Valid (j : Fin 302) (h : 33 ≤ j.val) :
    let route := (RouteRow033[j.val - 33]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 33, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 33 < 269 := @Nat.sub_lt_sub_right j.val 302 33 h j.isLt
  let k : Fin 269 := ⟨j.val - 33, hj⟩
  have he : 33 + (j.val - 33) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow033OK k
  unfold RouteRow033Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow033[j.val - 33]?.getD default)
    (packedImage 1 RouteRow033Reversals (j.val - 33) == 1)
    (blockIndex 33, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 33 (by decide)] using hk)
theorem RouteRow034Valid (j : Fin 302) (h : 34 ≤ j.val) :
    let route := (RouteRow034[j.val - 34]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 34, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 34 < 268 := @Nat.sub_lt_sub_right j.val 302 34 h j.isLt
  let k : Fin 268 := ⟨j.val - 34, hj⟩
  have he : 34 + (j.val - 34) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow034OK k
  unfold RouteRow034Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow034[j.val - 34]?.getD default)
    (packedImage 1 RouteRow034Reversals (j.val - 34) == 1)
    (blockIndex 34, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 34 (by decide)] using hk)
theorem RouteRow035Valid (j : Fin 302) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 35, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 267 := @Nat.sub_lt_sub_right j.val 302 35 h j.isLt
  let k : Fin 267 := ⟨j.val - 35, hj⟩
  have he : 35 + (j.val - 35) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow035OK k
  unfold RouteRow035Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow035[j.val - 35]?.getD default)
    (packedImage 1 RouteRow035Reversals (j.val - 35) == 1)
    (blockIndex 35, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 35 (by decide)] using hk)
theorem RouteRow036Valid (j : Fin 302) (h : 36 ≤ j.val) :
    let route := (RouteRow036[j.val - 36]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 36, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 36 < 266 := @Nat.sub_lt_sub_right j.val 302 36 h j.isLt
  let k : Fin 266 := ⟨j.val - 36, hj⟩
  have he : 36 + (j.val - 36) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow036OK k
  unfold RouteRow036Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow036[j.val - 36]?.getD default)
    (packedImage 1 RouteRow036Reversals (j.val - 36) == 1)
    (blockIndex 36, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 36 (by decide)] using hk)
theorem RouteRow037Valid (j : Fin 302) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 37, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 265 := @Nat.sub_lt_sub_right j.val 302 37 h j.isLt
  let k : Fin 265 := ⟨j.val - 37, hj⟩
  have he : 37 + (j.val - 37) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow037OK k
  unfold RouteRow037Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow037[j.val - 37]?.getD default)
    (packedImage 1 RouteRow037Reversals (j.val - 37) == 1)
    (blockIndex 37, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 37 (by decide)] using hk)
theorem RouteRow038Valid (j : Fin 302) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 38, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 264 := @Nat.sub_lt_sub_right j.val 302 38 h j.isLt
  let k : Fin 264 := ⟨j.val - 38, hj⟩
  have he : 38 + (j.val - 38) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow038OK k
  unfold RouteRow038Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow038[j.val - 38]?.getD default)
    (packedImage 1 RouteRow038Reversals (j.val - 38) == 1)
    (blockIndex 38, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 38 (by decide)] using hk)
theorem RouteRow039Valid (j : Fin 302) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 39, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 263 := @Nat.sub_lt_sub_right j.val 302 39 h j.isLt
  let k : Fin 263 := ⟨j.val - 39, hj⟩
  have he : 39 + (j.val - 39) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow039OK k
  unfold RouteRow039Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow039[j.val - 39]?.getD default)
    (packedImage 1 RouteRow039Reversals (j.val - 39) == 1)
    (blockIndex 39, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 39 (by decide)] using hk)
theorem RouteRow061Valid (j : Fin 302) (h : 61 ≤ j.val) :
    let route := (RouteRow061[j.val - 61]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 61, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 61 < 241 := @Nat.sub_lt_sub_right j.val 302 61 h j.isLt
  let k : Fin 241 := ⟨j.val - 61, hj⟩
  have he : 61 + (j.val - 61) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow061OK k
  unfold RouteRow061Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow061[j.val - 61]?.getD default)
    (packedImage 1 RouteRow061Reversals (j.val - 61) == 1)
    (blockIndex 61, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 61 (by decide)] using hk)
theorem RouteRow063Valid (j : Fin 302) (h : 63 ≤ j.val) :
    let route := (RouteRow063[j.val - 63]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 63, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 63 < 239 := @Nat.sub_lt_sub_right j.val 302 63 h j.isLt
  let k : Fin 239 := ⟨j.val - 63, hj⟩
  have he : 63 + (j.val - 63) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow063OK k
  unfold RouteRow063Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow063[j.val - 63]?.getD default)
    (packedImage 1 RouteRow063Reversals (j.val - 63) == 1)
    (blockIndex 63, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 63 (by decide)] using hk)
theorem RouteRow064Valid (j : Fin 302) (h : 64 ≤ j.val) :
    let route := (RouteRow064[j.val - 64]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 64, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 64 < 238 := @Nat.sub_lt_sub_right j.val 302 64 h j.isLt
  let k : Fin 238 := ⟨j.val - 64, hj⟩
  have he : 64 + (j.val - 64) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow064OK k
  unfold RouteRow064Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow064[j.val - 64]?.getD default)
    (packedImage 1 RouteRow064Reversals (j.val - 64) == 1)
    (blockIndex 64, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 64 (by decide)] using hk)
theorem RouteRow065Valid (j : Fin 302) (h : 65 ≤ j.val) :
    let route := (RouteRow065[j.val - 65]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 65, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 65 < 237 := @Nat.sub_lt_sub_right j.val 302 65 h j.isLt
  let k : Fin 237 := ⟨j.val - 65, hj⟩
  have he : 65 + (j.val - 65) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow065OK k
  unfold RouteRow065Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow065[j.val - 65]?.getD default)
    (packedImage 1 RouteRow065Reversals (j.val - 65) == 1)
    (blockIndex 65, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 65 (by decide)] using hk)
theorem RouteRow066Valid (j : Fin 302) (h : 66 ≤ j.val) :
    let route := (RouteRow066[j.val - 66]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 66, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 66 < 236 := @Nat.sub_lt_sub_right j.val 302 66 h j.isLt
  let k : Fin 236 := ⟨j.val - 66, hj⟩
  have he : 66 + (j.val - 66) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow066OK k
  unfold RouteRow066Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow066[j.val - 66]?.getD default)
    (packedImage 1 RouteRow066Reversals (j.val - 66) == 1)
    (blockIndex 66, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 66 (by decide)] using hk)
theorem RouteRow069Valid (j : Fin 302) (h : 69 ≤ j.val) :
    let route := (RouteRow069[j.val - 69]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 69, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 69 < 233 := @Nat.sub_lt_sub_right j.val 302 69 h j.isLt
  let k : Fin 233 := ⟨j.val - 69, hj⟩
  have he : 69 + (j.val - 69) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow069OK k
  unfold RouteRow069Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow069[j.val - 69]?.getD default)
    (packedImage 1 RouteRow069Reversals (j.val - 69) == 1)
    (blockIndex 69, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 69 (by decide)] using hk)
theorem RouteRow071Valid (j : Fin 302) (h : 71 ≤ j.val) :
    let route := (RouteRow071[j.val - 71]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 71, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 71 < 231 := @Nat.sub_lt_sub_right j.val 302 71 h j.isLt
  let k : Fin 231 := ⟨j.val - 71, hj⟩
  have he : 71 + (j.val - 71) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow071OK k
  unfold RouteRow071Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow071[j.val - 71]?.getD default)
    (packedImage 1 RouteRow071Reversals (j.val - 71) == 1)
    (blockIndex 71, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 71 (by decide)] using hk)
theorem RouteRow072Valid (j : Fin 302) (h : 72 ≤ j.val) :
    let route := (RouteRow072[j.val - 72]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 72, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 72 < 230 := @Nat.sub_lt_sub_right j.val 302 72 h j.isLt
  let k : Fin 230 := ⟨j.val - 72, hj⟩
  have he : 72 + (j.val - 72) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow072OK k
  unfold RouteRow072Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow072[j.val - 72]?.getD default)
    (packedImage 1 RouteRow072Reversals (j.val - 72) == 1)
    (blockIndex 72, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 72 (by decide)] using hk)
theorem RouteRow073Valid (j : Fin 302) (h : 73 ≤ j.val) :
    let route := (RouteRow073[j.val - 73]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 73, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 73 < 229 := @Nat.sub_lt_sub_right j.val 302 73 h j.isLt
  let k : Fin 229 := ⟨j.val - 73, hj⟩
  have he : 73 + (j.val - 73) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow073OK k
  unfold RouteRow073Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow073[j.val - 73]?.getD default)
    (packedImage 1 RouteRow073Reversals (j.val - 73) == 1)
    (blockIndex 73, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 73 (by decide)] using hk)
theorem RouteRow074Valid (j : Fin 302) (h : 74 ≤ j.val) :
    let route := (RouteRow074[j.val - 74]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 74, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 74 < 228 := @Nat.sub_lt_sub_right j.val 302 74 h j.isLt
  let k : Fin 228 := ⟨j.val - 74, hj⟩
  have he : 74 + (j.val - 74) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow074OK k
  unfold RouteRow074Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow074[j.val - 74]?.getD default)
    (packedImage 1 RouteRow074Reversals (j.val - 74) == 1)
    (blockIndex 74, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 74 (by decide)] using hk)
theorem RouteRow075Valid (j : Fin 302) (h : 75 ≤ j.val) :
    let route := (RouteRow075[j.val - 75]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 75, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 75 < 227 := @Nat.sub_lt_sub_right j.val 302 75 h j.isLt
  let k : Fin 227 := ⟨j.val - 75, hj⟩
  have he : 75 + (j.val - 75) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow075OK k
  unfold RouteRow075Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow075[j.val - 75]?.getD default)
    (packedImage 1 RouteRow075Reversals (j.val - 75) == 1)
    (blockIndex 75, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 75 (by decide)] using hk)
theorem RouteRow078Valid (j : Fin 302) (h : 78 ≤ j.val) :
    let route := (RouteRow078[j.val - 78]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 78, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 78 < 224 := @Nat.sub_lt_sub_right j.val 302 78 h j.isLt
  let k : Fin 224 := ⟨j.val - 78, hj⟩
  have he : 78 + (j.val - 78) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow078OK k
  unfold RouteRow078Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow078[j.val - 78]?.getD default)
    (packedImage 1 RouteRow078Reversals (j.val - 78) == 1)
    (blockIndex 78, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 78 (by decide)] using hk)
theorem RouteRow079Valid (j : Fin 302) (h : 79 ≤ j.val) :
    let route := (RouteRow079[j.val - 79]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 79, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 79 < 223 := @Nat.sub_lt_sub_right j.val 302 79 h j.isLt
  let k : Fin 223 := ⟨j.val - 79, hj⟩
  have he : 79 + (j.val - 79) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow079OK k
  unfold RouteRow079Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow079[j.val - 79]?.getD default)
    (packedImage 1 RouteRow079Reversals (j.val - 79) == 1)
    (blockIndex 79, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 79 (by decide)] using hk)
theorem RouteRow082Valid (j : Fin 302) (h : 82 ≤ j.val) :
    let route := (RouteRow082[j.val - 82]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 82, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 82 < 220 := @Nat.sub_lt_sub_right j.val 302 82 h j.isLt
  let k : Fin 220 := ⟨j.val - 82, hj⟩
  have he : 82 + (j.val - 82) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow082OK k
  unfold RouteRow082Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow082[j.val - 82]?.getD default)
    (packedImage 1 RouteRow082Reversals (j.val - 82) == 1)
    (blockIndex 82, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 82 (by decide)] using hk)
theorem RouteRow083Valid (j : Fin 302) (h : 83 ≤ j.val) :
    let route := (RouteRow083[j.val - 83]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 83, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 83 < 219 := @Nat.sub_lt_sub_right j.val 302 83 h j.isLt
  let k : Fin 219 := ⟨j.val - 83, hj⟩
  have he : 83 + (j.val - 83) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow083OK k
  unfold RouteRow083Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow083[j.val - 83]?.getD default)
    (packedImage 1 RouteRow083Reversals (j.val - 83) == 1)
    (blockIndex 83, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 83 (by decide)] using hk)
theorem RouteRow084Valid (j : Fin 302) (h : 84 ≤ j.val) :
    let route := (RouteRow084[j.val - 84]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 84, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 84 < 218 := @Nat.sub_lt_sub_right j.val 302 84 h j.isLt
  let k : Fin 218 := ⟨j.val - 84, hj⟩
  have he : 84 + (j.val - 84) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow084OK k
  unfold RouteRow084Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow084[j.val - 84]?.getD default)
    (packedImage 1 RouteRow084Reversals (j.val - 84) == 1)
    (blockIndex 84, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 84 (by decide)] using hk)
theorem RouteRow085Valid (j : Fin 302) (h : 85 ≤ j.val) :
    let route := (RouteRow085[j.val - 85]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 85, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 85 < 217 := @Nat.sub_lt_sub_right j.val 302 85 h j.isLt
  let k : Fin 217 := ⟨j.val - 85, hj⟩
  have he : 85 + (j.val - 85) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow085OK k
  unfold RouteRow085Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow085[j.val - 85]?.getD default)
    (packedImage 1 RouteRow085Reversals (j.val - 85) == 1)
    (blockIndex 85, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 85 (by decide)] using hk)
theorem RouteRow086Valid (j : Fin 302) (h : 86 ≤ j.val) :
    let route := (RouteRow086[j.val - 86]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 86, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 86 < 216 := @Nat.sub_lt_sub_right j.val 302 86 h j.isLt
  let k : Fin 216 := ⟨j.val - 86, hj⟩
  have he : 86 + (j.val - 86) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow086OK k
  unfold RouteRow086Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow086[j.val - 86]?.getD default)
    (packedImage 1 RouteRow086Reversals (j.val - 86) == 1)
    (blockIndex 86, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 86 (by decide)] using hk)
theorem RouteRow087Valid (j : Fin 302) (h : 87 ≤ j.val) :
    let route := (RouteRow087[j.val - 87]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 87, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 87 < 215 := @Nat.sub_lt_sub_right j.val 302 87 h j.isLt
  let k : Fin 215 := ⟨j.val - 87, hj⟩
  have he : 87 + (j.val - 87) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow087OK k
  unfold RouteRow087Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow087[j.val - 87]?.getD default)
    (packedImage 1 RouteRow087Reversals (j.val - 87) == 1)
    (blockIndex 87, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 87 (by decide)] using hk)
theorem RouteRow090Valid (j : Fin 302) (h : 90 ≤ j.val) :
    let route := (RouteRow090[j.val - 90]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 90, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 90 < 212 := @Nat.sub_lt_sub_right j.val 302 90 h j.isLt
  let k : Fin 212 := ⟨j.val - 90, hj⟩
  have he : 90 + (j.val - 90) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow090OK k
  unfold RouteRow090Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow090[j.val - 90]?.getD default)
    (packedImage 1 RouteRow090Reversals (j.val - 90) == 1)
    (blockIndex 90, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 90 (by decide)] using hk)
theorem RouteRow091Valid (j : Fin 302) (h : 91 ≤ j.val) :
    let route := (RouteRow091[j.val - 91]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 91, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 91 < 211 := @Nat.sub_lt_sub_right j.val 302 91 h j.isLt
  let k : Fin 211 := ⟨j.val - 91, hj⟩
  have he : 91 + (j.val - 91) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow091OK k
  unfold RouteRow091Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow091[j.val - 91]?.getD default)
    (packedImage 1 RouteRow091Reversals (j.val - 91) == 1)
    (blockIndex 91, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 91 (by decide)] using hk)
theorem RouteRow093Valid (j : Fin 302) (h : 93 ≤ j.val) :
    let route := (RouteRow093[j.val - 93]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 93, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 93 < 209 := @Nat.sub_lt_sub_right j.val 302 93 h j.isLt
  let k : Fin 209 := ⟨j.val - 93, hj⟩
  have he : 93 + (j.val - 93) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow093OK k
  unfold RouteRow093Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow093[j.val - 93]?.getD default)
    (packedImage 1 RouteRow093Reversals (j.val - 93) == 1)
    (blockIndex 93, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 93 (by decide)] using hk)
theorem RouteRow094Valid (j : Fin 302) (h : 94 ≤ j.val) :
    let route := (RouteRow094[j.val - 94]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 94, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 94 < 208 := @Nat.sub_lt_sub_right j.val 302 94 h j.isLt
  let k : Fin 208 := ⟨j.val - 94, hj⟩
  have he : 94 + (j.val - 94) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow094OK k
  unfold RouteRow094Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow094[j.val - 94]?.getD default)
    (packedImage 1 RouteRow094Reversals (j.val - 94) == 1)
    (blockIndex 94, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 94 (by decide)] using hk)
theorem RouteRow095Valid (j : Fin 302) (h : 95 ≤ j.val) :
    let route := (RouteRow095[j.val - 95]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 95, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 95 < 207 := @Nat.sub_lt_sub_right j.val 302 95 h j.isLt
  let k : Fin 207 := ⟨j.val - 95, hj⟩
  have he : 95 + (j.val - 95) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow095OK k
  unfold RouteRow095Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow095[j.val - 95]?.getD default)
    (packedImage 1 RouteRow095Reversals (j.val - 95) == 1)
    (blockIndex 95, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 95 (by decide)] using hk)
theorem RouteRow096Valid (j : Fin 302) (h : 96 ≤ j.val) :
    let route := (RouteRow096[j.val - 96]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 96, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 96 < 206 := @Nat.sub_lt_sub_right j.val 302 96 h j.isLt
  let k : Fin 206 := ⟨j.val - 96, hj⟩
  have he : 96 + (j.val - 96) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow096OK k
  unfold RouteRow096Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow096[j.val - 96]?.getD default)
    (packedImage 1 RouteRow096Reversals (j.val - 96) == 1)
    (blockIndex 96, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 96 (by decide)] using hk)
theorem RouteRow098Valid (j : Fin 302) (h : 98 ≤ j.val) :
    let route := (RouteRow098[j.val - 98]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 98, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 98 < 204 := @Nat.sub_lt_sub_right j.val 302 98 h j.isLt
  let k : Fin 204 := ⟨j.val - 98, hj⟩
  have he : 98 + (j.val - 98) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow098OK k
  unfold RouteRow098Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow098[j.val - 98]?.getD default)
    (packedImage 1 RouteRow098Reversals (j.val - 98) == 1)
    (blockIndex 98, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 98 (by decide)] using hk)
theorem RouteRow099Valid (j : Fin 302) (h : 99 ≤ j.val) :
    let route := (RouteRow099[j.val - 99]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 99, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 99 < 203 := @Nat.sub_lt_sub_right j.val 302 99 h j.isLt
  let k : Fin 203 := ⟨j.val - 99, hj⟩
  have he : 99 + (j.val - 99) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow099OK k
  unfold RouteRow099Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow099[j.val - 99]?.getD default)
    (packedImage 1 RouteRow099Reversals (j.val - 99) == 1)
    (blockIndex 99, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 99 (by decide)] using hk)
theorem RouteRow100Valid (j : Fin 302) (h : 100 ≤ j.val) :
    let route := (RouteRow100[j.val - 100]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 100, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 100 < 202 := @Nat.sub_lt_sub_right j.val 302 100 h j.isLt
  let k : Fin 202 := ⟨j.val - 100, hj⟩
  have he : 100 + (j.val - 100) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow100OK k
  unfold RouteRow100Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow100[j.val - 100]?.getD default)
    (packedImage 1 RouteRow100Reversals (j.val - 100) == 1)
    (blockIndex 100, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 100 (by decide)] using hk)
theorem RouteRow101Valid (j : Fin 302) (h : 101 ≤ j.val) :
    let route := (RouteRow101[j.val - 101]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 101, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 101 < 201 := @Nat.sub_lt_sub_right j.val 302 101 h j.isLt
  let k : Fin 201 := ⟨j.val - 101, hj⟩
  have he : 101 + (j.val - 101) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow101OK k
  unfold RouteRow101Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow101[j.val - 101]?.getD default)
    (packedImage 1 RouteRow101Reversals (j.val - 101) == 1)
    (blockIndex 101, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 101 (by decide)] using hk)
theorem RouteRow102Valid (j : Fin 302) (h : 102 ≤ j.val) :
    let route := (RouteRow102[j.val - 102]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 102, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 102 < 200 := @Nat.sub_lt_sub_right j.val 302 102 h j.isLt
  let k : Fin 200 := ⟨j.val - 102, hj⟩
  have he : 102 + (j.val - 102) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow102OK k
  unfold RouteRow102Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow102[j.val - 102]?.getD default)
    (packedImage 1 RouteRow102Reversals (j.val - 102) == 1)
    (blockIndex 102, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 102 (by decide)] using hk)
theorem RouteRow103Valid (j : Fin 302) (h : 103 ≤ j.val) :
    let route := (RouteRow103[j.val - 103]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 103, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 103 < 199 := @Nat.sub_lt_sub_right j.val 302 103 h j.isLt
  let k : Fin 199 := ⟨j.val - 103, hj⟩
  have he : 103 + (j.val - 103) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow103OK k
  unfold RouteRow103Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow103[j.val - 103]?.getD default)
    (packedImage 1 RouteRow103Reversals (j.val - 103) == 1)
    (blockIndex 103, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 103 (by decide)] using hk)
theorem RouteRow104Valid (j : Fin 302) (h : 104 ≤ j.val) :
    let route := (RouteRow104[j.val - 104]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 104, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 104 < 198 := @Nat.sub_lt_sub_right j.val 302 104 h j.isLt
  let k : Fin 198 := ⟨j.val - 104, hj⟩
  have he : 104 + (j.val - 104) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow104OK k
  unfold RouteRow104Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow104[j.val - 104]?.getD default)
    (packedImage 1 RouteRow104Reversals (j.val - 104) == 1)
    (blockIndex 104, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 104 (by decide)] using hk)
theorem RouteRow105Valid (j : Fin 302) (h : 105 ≤ j.val) :
    let route := (RouteRow105[j.val - 105]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 105, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 105 < 197 := @Nat.sub_lt_sub_right j.val 302 105 h j.isLt
  let k : Fin 197 := ⟨j.val - 105, hj⟩
  have he : 105 + (j.val - 105) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow105OK k
  unfold RouteRow105Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow105[j.val - 105]?.getD default)
    (packedImage 1 RouteRow105Reversals (j.val - 105) == 1)
    (blockIndex 105, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 105 (by decide)] using hk)
theorem RouteRow106Valid (j : Fin 302) (h : 106 ≤ j.val) :
    let route := (RouteRow106[j.val - 106]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 106, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 106 < 196 := @Nat.sub_lt_sub_right j.val 302 106 h j.isLt
  let k : Fin 196 := ⟨j.val - 106, hj⟩
  have he : 106 + (j.val - 106) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow106OK k
  unfold RouteRow106Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow106[j.val - 106]?.getD default)
    (packedImage 1 RouteRow106Reversals (j.val - 106) == 1)
    (blockIndex 106, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 106 (by decide)] using hk)
theorem RouteRow107Valid (j : Fin 302) (h : 107 ≤ j.val) :
    let route := (RouteRow107[j.val - 107]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 107, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 107 < 195 := @Nat.sub_lt_sub_right j.val 302 107 h j.isLt
  let k : Fin 195 := ⟨j.val - 107, hj⟩
  have he : 107 + (j.val - 107) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow107OK k
  unfold RouteRow107Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow107[j.val - 107]?.getD default)
    (packedImage 1 RouteRow107Reversals (j.val - 107) == 1)
    (blockIndex 107, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 107 (by decide)] using hk)
theorem RouteRow108Valid (j : Fin 302) (h : 108 ≤ j.val) :
    let route := (RouteRow108[j.val - 108]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 108, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 108 < 194 := @Nat.sub_lt_sub_right j.val 302 108 h j.isLt
  let k : Fin 194 := ⟨j.val - 108, hj⟩
  have he : 108 + (j.val - 108) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow108OK k
  unfold RouteRow108Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow108[j.val - 108]?.getD default)
    (packedImage 1 RouteRow108Reversals (j.val - 108) == 1)
    (blockIndex 108, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 108 (by decide)] using hk)
theorem RouteRow109Valid (j : Fin 302) (h : 109 ≤ j.val) :
    let route := (RouteRow109[j.val - 109]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 109, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 109 < 193 := @Nat.sub_lt_sub_right j.val 302 109 h j.isLt
  let k : Fin 193 := ⟨j.val - 109, hj⟩
  have he : 109 + (j.val - 109) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow109OK k
  unfold RouteRow109Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow109[j.val - 109]?.getD default)
    (packedImage 1 RouteRow109Reversals (j.val - 109) == 1)
    (blockIndex 109, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 109 (by decide)] using hk)
theorem RouteRow110Valid (j : Fin 302) (h : 110 ≤ j.val) :
    let route := (RouteRow110[j.val - 110]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 110, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 110 < 192 := @Nat.sub_lt_sub_right j.val 302 110 h j.isLt
  let k : Fin 192 := ⟨j.val - 110, hj⟩
  have he : 110 + (j.val - 110) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow110OK k
  unfold RouteRow110Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow110[j.val - 110]?.getD default)
    (packedImage 1 RouteRow110Reversals (j.val - 110) == 1)
    (blockIndex 110, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 110 (by decide)] using hk)
theorem RouteRow111Valid (j : Fin 302) (h : 111 ≤ j.val) :
    let route := (RouteRow111[j.val - 111]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 111, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 111 < 191 := @Nat.sub_lt_sub_right j.val 302 111 h j.isLt
  let k : Fin 191 := ⟨j.val - 111, hj⟩
  have he : 111 + (j.val - 111) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow111OK k
  unfold RouteRow111Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow111[j.val - 111]?.getD default)
    (packedImage 1 RouteRow111Reversals (j.val - 111) == 1)
    (blockIndex 111, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 111 (by decide)] using hk)
theorem RouteRow112Valid (j : Fin 302) (h : 112 ≤ j.val) :
    let route := (RouteRow112[j.val - 112]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 112, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 112 < 190 := @Nat.sub_lt_sub_right j.val 302 112 h j.isLt
  let k : Fin 190 := ⟨j.val - 112, hj⟩
  have he : 112 + (j.val - 112) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow112OK k
  unfold RouteRow112Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow112[j.val - 112]?.getD default)
    (packedImage 1 RouteRow112Reversals (j.val - 112) == 1)
    (blockIndex 112, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 112 (by decide)] using hk)
theorem RouteRow113Valid (j : Fin 302) (h : 113 ≤ j.val) :
    let route := (RouteRow113[j.val - 113]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 113, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 113 < 189 := @Nat.sub_lt_sub_right j.val 302 113 h j.isLt
  let k : Fin 189 := ⟨j.val - 113, hj⟩
  have he : 113 + (j.val - 113) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow113OK k
  unfold RouteRow113Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow113[j.val - 113]?.getD default)
    (packedImage 1 RouteRow113Reversals (j.val - 113) == 1)
    (blockIndex 113, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 113 (by decide)] using hk)
theorem RouteRow114Valid (j : Fin 302) (h : 114 ≤ j.val) :
    let route := (RouteRow114[j.val - 114]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 114, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 114 < 188 := @Nat.sub_lt_sub_right j.val 302 114 h j.isLt
  let k : Fin 188 := ⟨j.val - 114, hj⟩
  have he : 114 + (j.val - 114) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow114OK k
  unfold RouteRow114Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow114[j.val - 114]?.getD default)
    (packedImage 1 RouteRow114Reversals (j.val - 114) == 1)
    (blockIndex 114, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 114 (by decide)] using hk)
theorem RouteRow115Valid (j : Fin 302) (h : 115 ≤ j.val) :
    let route := (RouteRow115[j.val - 115]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 115, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 115 < 187 := @Nat.sub_lt_sub_right j.val 302 115 h j.isLt
  let k : Fin 187 := ⟨j.val - 115, hj⟩
  have he : 115 + (j.val - 115) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow115OK k
  unfold RouteRow115Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow115[j.val - 115]?.getD default)
    (packedImage 1 RouteRow115Reversals (j.val - 115) == 1)
    (blockIndex 115, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 115 (by decide)] using hk)
theorem RouteRow133Valid (j : Fin 302) (h : 133 ≤ j.val) :
    let route := (RouteRow133[j.val - 133]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 133, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 133 < 169 := @Nat.sub_lt_sub_right j.val 302 133 h j.isLt
  let k : Fin 169 := ⟨j.val - 133, hj⟩
  have he : 133 + (j.val - 133) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow133OK k
  unfold RouteRow133Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow133[j.val - 133]?.getD default)
    (packedImage 1 RouteRow133Reversals (j.val - 133) == 1)
    (blockIndex 133, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 133 (by decide)] using hk)
theorem RouteRow135Valid (j : Fin 302) (h : 135 ≤ j.val) :
    let route := (RouteRow135[j.val - 135]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 135, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 135 < 167 := @Nat.sub_lt_sub_right j.val 302 135 h j.isLt
  let k : Fin 167 := ⟨j.val - 135, hj⟩
  have he : 135 + (j.val - 135) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow135OK k
  unfold RouteRow135Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow135[j.val - 135]?.getD default)
    (packedImage 1 RouteRow135Reversals (j.val - 135) == 1)
    (blockIndex 135, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 135 (by decide)] using hk)
theorem RouteRow136Valid (j : Fin 302) (h : 136 ≤ j.val) :
    let route := (RouteRow136[j.val - 136]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 136, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 136 < 166 := @Nat.sub_lt_sub_right j.val 302 136 h j.isLt
  let k : Fin 166 := ⟨j.val - 136, hj⟩
  have he : 136 + (j.val - 136) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow136OK k
  unfold RouteRow136Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow136[j.val - 136]?.getD default)
    (packedImage 1 RouteRow136Reversals (j.val - 136) == 1)
    (blockIndex 136, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 136 (by decide)] using hk)
theorem RouteRow137Valid (j : Fin 302) (h : 137 ≤ j.val) :
    let route := (RouteRow137[j.val - 137]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 137, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 137 < 165 := @Nat.sub_lt_sub_right j.val 302 137 h j.isLt
  let k : Fin 165 := ⟨j.val - 137, hj⟩
  have he : 137 + (j.val - 137) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow137OK k
  unfold RouteRow137Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow137[j.val - 137]?.getD default)
    (packedImage 1 RouteRow137Reversals (j.val - 137) == 1)
    (blockIndex 137, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 137 (by decide)] using hk)
theorem RouteRow138Valid (j : Fin 302) (h : 138 ≤ j.val) :
    let route := (RouteRow138[j.val - 138]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 138, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 138 < 164 := @Nat.sub_lt_sub_right j.val 302 138 h j.isLt
  let k : Fin 164 := ⟨j.val - 138, hj⟩
  have he : 138 + (j.val - 138) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow138OK k
  unfold RouteRow138Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow138[j.val - 138]?.getD default)
    (packedImage 1 RouteRow138Reversals (j.val - 138) == 1)
    (blockIndex 138, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 138 (by decide)] using hk)
theorem RouteRow141Valid (j : Fin 302) (h : 141 ≤ j.val) :
    let route := (RouteRow141[j.val - 141]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 141, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 141 < 161 := @Nat.sub_lt_sub_right j.val 302 141 h j.isLt
  let k : Fin 161 := ⟨j.val - 141, hj⟩
  have he : 141 + (j.val - 141) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow141OK k
  unfold RouteRow141Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow141[j.val - 141]?.getD default)
    (packedImage 1 RouteRow141Reversals (j.val - 141) == 1)
    (blockIndex 141, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 141 (by decide)] using hk)
theorem RouteRow142Valid (j : Fin 302) (h : 142 ≤ j.val) :
    let route := (RouteRow142[j.val - 142]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 142, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 142 < 160 := @Nat.sub_lt_sub_right j.val 302 142 h j.isLt
  let k : Fin 160 := ⟨j.val - 142, hj⟩
  have he : 142 + (j.val - 142) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow142OK k
  unfold RouteRow142Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow142[j.val - 142]?.getD default)
    (packedImage 1 RouteRow142Reversals (j.val - 142) == 1)
    (blockIndex 142, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 142 (by decide)] using hk)
theorem RouteRow144Valid (j : Fin 302) (h : 144 ≤ j.val) :
    let route := (RouteRow144[j.val - 144]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 144, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 144 < 158 := @Nat.sub_lt_sub_right j.val 302 144 h j.isLt
  let k : Fin 158 := ⟨j.val - 144, hj⟩
  have he : 144 + (j.val - 144) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow144OK k
  unfold RouteRow144Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow144[j.val - 144]?.getD default)
    (packedImage 1 RouteRow144Reversals (j.val - 144) == 1)
    (blockIndex 144, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 144 (by decide)] using hk)
theorem RouteRow145Valid (j : Fin 302) (h : 145 ≤ j.val) :
    let route := (RouteRow145[j.val - 145]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 145, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 145 < 157 := @Nat.sub_lt_sub_right j.val 302 145 h j.isLt
  let k : Fin 157 := ⟨j.val - 145, hj⟩
  have he : 145 + (j.val - 145) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow145OK k
  unfold RouteRow145Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow145[j.val - 145]?.getD default)
    (packedImage 1 RouteRow145Reversals (j.val - 145) == 1)
    (blockIndex 145, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 145 (by decide)] using hk)
theorem RouteRow146Valid (j : Fin 302) (h : 146 ≤ j.val) :
    let route := (RouteRow146[j.val - 146]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 146, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 146 < 156 := @Nat.sub_lt_sub_right j.val 302 146 h j.isLt
  let k : Fin 156 := ⟨j.val - 146, hj⟩
  have he : 146 + (j.val - 146) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow146OK k
  unfold RouteRow146Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow146[j.val - 146]?.getD default)
    (packedImage 1 RouteRow146Reversals (j.val - 146) == 1)
    (blockIndex 146, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 146 (by decide)] using hk)
theorem RouteRow147Valid (j : Fin 302) (h : 147 ≤ j.val) :
    let route := (RouteRow147[j.val - 147]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 147, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 147 < 155 := @Nat.sub_lt_sub_right j.val 302 147 h j.isLt
  let k : Fin 155 := ⟨j.val - 147, hj⟩
  have he : 147 + (j.val - 147) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow147OK k
  unfold RouteRow147Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow147[j.val - 147]?.getD default)
    (packedImage 1 RouteRow147Reversals (j.val - 147) == 1)
    (blockIndex 147, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 147 (by decide)] using hk)
theorem RouteRow148Valid (j : Fin 302) (h : 148 ≤ j.val) :
    let route := (RouteRow148[j.val - 148]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 148, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 148 < 154 := @Nat.sub_lt_sub_right j.val 302 148 h j.isLt
  let k : Fin 154 := ⟨j.val - 148, hj⟩
  have he : 148 + (j.val - 148) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow148OK k
  unfold RouteRow148Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow148[j.val - 148]?.getD default)
    (packedImage 1 RouteRow148Reversals (j.val - 148) == 1)
    (blockIndex 148, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 148 (by decide)] using hk)
theorem RouteRow151Valid (j : Fin 302) (h : 151 ≤ j.val) :
    let route := (RouteRow151[j.val - 151]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 151, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 151 < 151 := @Nat.sub_lt_sub_right j.val 302 151 h j.isLt
  let k : Fin 151 := ⟨j.val - 151, hj⟩
  have he : 151 + (j.val - 151) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow151OK k
  unfold RouteRow151Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow151[j.val - 151]?.getD default)
    (packedImage 1 RouteRow151Reversals (j.val - 151) == 1)
    (blockIndex 151, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 151 (by decide)] using hk)
theorem RouteRow152Valid (j : Fin 302) (h : 152 ≤ j.val) :
    let route := (RouteRow152[j.val - 152]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 152, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 152 < 150 := @Nat.sub_lt_sub_right j.val 302 152 h j.isLt
  let k : Fin 150 := ⟨j.val - 152, hj⟩
  have he : 152 + (j.val - 152) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow152OK k
  unfold RouteRow152Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow152[j.val - 152]?.getD default)
    (packedImage 1 RouteRow152Reversals (j.val - 152) == 1)
    (blockIndex 152, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 152 (by decide)] using hk)
theorem RouteRow153Valid (j : Fin 302) (h : 153 ≤ j.val) :
    let route := (RouteRow153[j.val - 153]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 153, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 153 < 149 := @Nat.sub_lt_sub_right j.val 302 153 h j.isLt
  let k : Fin 149 := ⟨j.val - 153, hj⟩
  have he : 153 + (j.val - 153) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow153OK k
  unfold RouteRow153Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow153[j.val - 153]?.getD default)
    (packedImage 1 RouteRow153Reversals (j.val - 153) == 1)
    (blockIndex 153, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 153 (by decide)] using hk)
theorem RouteRow156Valid (j : Fin 302) (h : 156 ≤ j.val) :
    let route := (RouteRow156[j.val - 156]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 156, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 156 < 146 := @Nat.sub_lt_sub_right j.val 302 156 h j.isLt
  let k : Fin 146 := ⟨j.val - 156, hj⟩
  have he : 156 + (j.val - 156) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow156OK k
  unfold RouteRow156Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow156[j.val - 156]?.getD default)
    (packedImage 1 RouteRow156Reversals (j.val - 156) == 1)
    (blockIndex 156, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 156 (by decide)] using hk)
theorem RouteRow157Valid (j : Fin 302) (h : 157 ≤ j.val) :
    let route := (RouteRow157[j.val - 157]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 157, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 157 < 145 := @Nat.sub_lt_sub_right j.val 302 157 h j.isLt
  let k : Fin 145 := ⟨j.val - 157, hj⟩
  have he : 157 + (j.val - 157) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow157OK k
  unfold RouteRow157Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow157[j.val - 157]?.getD default)
    (packedImage 1 RouteRow157Reversals (j.val - 157) == 1)
    (blockIndex 157, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 157 (by decide)] using hk)
theorem RouteRow158Valid (j : Fin 302) (h : 158 ≤ j.val) :
    let route := (RouteRow158[j.val - 158]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 158, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 158 < 144 := @Nat.sub_lt_sub_right j.val 302 158 h j.isLt
  let k : Fin 144 := ⟨j.val - 158, hj⟩
  have he : 158 + (j.val - 158) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow158OK k
  unfold RouteRow158Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow158[j.val - 158]?.getD default)
    (packedImage 1 RouteRow158Reversals (j.val - 158) == 1)
    (blockIndex 158, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 158 (by decide)] using hk)
theorem RouteRow159Valid (j : Fin 302) (h : 159 ≤ j.val) :
    let route := (RouteRow159[j.val - 159]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 159, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 159 < 143 := @Nat.sub_lt_sub_right j.val 302 159 h j.isLt
  let k : Fin 143 := ⟨j.val - 159, hj⟩
  have he : 159 + (j.val - 159) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow159OK k
  unfold RouteRow159Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow159[j.val - 159]?.getD default)
    (packedImage 1 RouteRow159Reversals (j.val - 159) == 1)
    (blockIndex 159, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 159 (by decide)] using hk)
theorem RouteRow160Valid (j : Fin 302) (h : 160 ≤ j.val) :
    let route := (RouteRow160[j.val - 160]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 160, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 160 < 142 := @Nat.sub_lt_sub_right j.val 302 160 h j.isLt
  let k : Fin 142 := ⟨j.val - 160, hj⟩
  have he : 160 + (j.val - 160) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow160OK k
  unfold RouteRow160Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow160[j.val - 160]?.getD default)
    (packedImage 1 RouteRow160Reversals (j.val - 160) == 1)
    (blockIndex 160, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 160 (by decide)] using hk)
theorem RouteRow161Valid (j : Fin 302) (h : 161 ≤ j.val) :
    let route := (RouteRow161[j.val - 161]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 161, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 161 < 141 := @Nat.sub_lt_sub_right j.val 302 161 h j.isLt
  let k : Fin 141 := ⟨j.val - 161, hj⟩
  have he : 161 + (j.val - 161) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow161OK k
  unfold RouteRow161Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow161[j.val - 161]?.getD default)
    (packedImage 1 RouteRow161Reversals (j.val - 161) == 1)
    (blockIndex 161, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 161 (by decide)] using hk)
theorem RouteRow164Valid (j : Fin 302) (h : 164 ≤ j.val) :
    let route := (RouteRow164[j.val - 164]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 164, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 164 < 138 := @Nat.sub_lt_sub_right j.val 302 164 h j.isLt
  let k : Fin 138 := ⟨j.val - 164, hj⟩
  have he : 164 + (j.val - 164) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow164OK k
  unfold RouteRow164Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow164[j.val - 164]?.getD default)
    (packedImage 1 RouteRow164Reversals (j.val - 164) == 1)
    (blockIndex 164, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 164 (by decide)] using hk)
theorem RouteRow165Valid (j : Fin 302) (h : 165 ≤ j.val) :
    let route := (RouteRow165[j.val - 165]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 165, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 165 < 137 := @Nat.sub_lt_sub_right j.val 302 165 h j.isLt
  let k : Fin 137 := ⟨j.val - 165, hj⟩
  have he : 165 + (j.val - 165) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow165OK k
  unfold RouteRow165Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow165[j.val - 165]?.getD default)
    (packedImage 1 RouteRow165Reversals (j.val - 165) == 1)
    (blockIndex 165, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 165 (by decide)] using hk)
theorem RouteRow167Valid (j : Fin 302) (h : 167 ≤ j.val) :
    let route := (RouteRow167[j.val - 167]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 167, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 167 < 135 := @Nat.sub_lt_sub_right j.val 302 167 h j.isLt
  let k : Fin 135 := ⟨j.val - 167, hj⟩
  have he : 167 + (j.val - 167) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow167OK k
  unfold RouteRow167Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow167[j.val - 167]?.getD default)
    (packedImage 1 RouteRow167Reversals (j.val - 167) == 1)
    (blockIndex 167, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 167 (by decide)] using hk)
theorem RouteRow168Valid (j : Fin 302) (h : 168 ≤ j.val) :
    let route := (RouteRow168[j.val - 168]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 168, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 168 < 134 := @Nat.sub_lt_sub_right j.val 302 168 h j.isLt
  let k : Fin 134 := ⟨j.val - 168, hj⟩
  have he : 168 + (j.val - 168) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow168OK k
  unfold RouteRow168Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow168[j.val - 168]?.getD default)
    (packedImage 1 RouteRow168Reversals (j.val - 168) == 1)
    (blockIndex 168, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 168 (by decide)] using hk)
theorem RouteRow169Valid (j : Fin 302) (h : 169 ≤ j.val) :
    let route := (RouteRow169[j.val - 169]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 169, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 169 < 133 := @Nat.sub_lt_sub_right j.val 302 169 h j.isLt
  let k : Fin 133 := ⟨j.val - 169, hj⟩
  have he : 169 + (j.val - 169) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow169OK k
  unfold RouteRow169Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow169[j.val - 169]?.getD default)
    (packedImage 1 RouteRow169Reversals (j.val - 169) == 1)
    (blockIndex 169, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 169 (by decide)] using hk)
theorem RouteRow170Valid (j : Fin 302) (h : 170 ≤ j.val) :
    let route := (RouteRow170[j.val - 170]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 170, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 170 < 132 := @Nat.sub_lt_sub_right j.val 302 170 h j.isLt
  let k : Fin 132 := ⟨j.val - 170, hj⟩
  have he : 170 + (j.val - 170) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow170OK k
  unfold RouteRow170Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow170[j.val - 170]?.getD default)
    (packedImage 1 RouteRow170Reversals (j.val - 170) == 1)
    (blockIndex 170, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 170 (by decide)] using hk)
theorem RouteRow172Valid (j : Fin 302) (h : 172 ≤ j.val) :
    let route := (RouteRow172[j.val - 172]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 172, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 172 < 130 := @Nat.sub_lt_sub_right j.val 302 172 h j.isLt
  let k : Fin 130 := ⟨j.val - 172, hj⟩
  have he : 172 + (j.val - 172) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow172OK k
  unfold RouteRow172Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow172[j.val - 172]?.getD default)
    (packedImage 1 RouteRow172Reversals (j.val - 172) == 1)
    (blockIndex 172, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 172 (by decide)] using hk)
theorem RouteRow173Valid (j : Fin 302) (h : 173 ≤ j.val) :
    let route := (RouteRow173[j.val - 173]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 173, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 173 < 129 := @Nat.sub_lt_sub_right j.val 302 173 h j.isLt
  let k : Fin 129 := ⟨j.val - 173, hj⟩
  have he : 173 + (j.val - 173) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow173OK k
  unfold RouteRow173Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow173[j.val - 173]?.getD default)
    (packedImage 1 RouteRow173Reversals (j.val - 173) == 1)
    (blockIndex 173, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 173 (by decide)] using hk)
theorem RouteRow174Valid (j : Fin 302) (h : 174 ≤ j.val) :
    let route := (RouteRow174[j.val - 174]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 174, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 174 < 128 := @Nat.sub_lt_sub_right j.val 302 174 h j.isLt
  let k : Fin 128 := ⟨j.val - 174, hj⟩
  have he : 174 + (j.val - 174) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow174OK k
  unfold RouteRow174Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow174[j.val - 174]?.getD default)
    (packedImage 1 RouteRow174Reversals (j.val - 174) == 1)
    (blockIndex 174, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 174 (by decide)] using hk)
theorem RouteRow175Valid (j : Fin 302) (h : 175 ≤ j.val) :
    let route := (RouteRow175[j.val - 175]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 175, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 175 < 127 := @Nat.sub_lt_sub_right j.val 302 175 h j.isLt
  let k : Fin 127 := ⟨j.val - 175, hj⟩
  have he : 175 + (j.val - 175) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow175OK k
  unfold RouteRow175Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow175[j.val - 175]?.getD default)
    (packedImage 1 RouteRow175Reversals (j.val - 175) == 1)
    (blockIndex 175, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 175 (by decide)] using hk)
theorem RouteRow176Valid (j : Fin 302) (h : 176 ≤ j.val) :
    let route := (RouteRow176[j.val - 176]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 176, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 176 < 126 := @Nat.sub_lt_sub_right j.val 302 176 h j.isLt
  let k : Fin 126 := ⟨j.val - 176, hj⟩
  have he : 176 + (j.val - 176) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow176OK k
  unfold RouteRow176Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow176[j.val - 176]?.getD default)
    (packedImage 1 RouteRow176Reversals (j.val - 176) == 1)
    (blockIndex 176, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 176 (by decide)] using hk)
theorem RouteRow177Valid (j : Fin 302) (h : 177 ≤ j.val) :
    let route := (RouteRow177[j.val - 177]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 177, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 177 < 125 := @Nat.sub_lt_sub_right j.val 302 177 h j.isLt
  let k : Fin 125 := ⟨j.val - 177, hj⟩
  have he : 177 + (j.val - 177) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow177OK k
  unfold RouteRow177Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow177[j.val - 177]?.getD default)
    (packedImage 1 RouteRow177Reversals (j.val - 177) == 1)
    (blockIndex 177, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 177 (by decide)] using hk)
theorem RouteRow178Valid (j : Fin 302) (h : 178 ≤ j.val) :
    let route := (RouteRow178[j.val - 178]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 178, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 178 < 124 := @Nat.sub_lt_sub_right j.val 302 178 h j.isLt
  let k : Fin 124 := ⟨j.val - 178, hj⟩
  have he : 178 + (j.val - 178) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow178OK k
  unfold RouteRow178Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow178[j.val - 178]?.getD default)
    (packedImage 1 RouteRow178Reversals (j.val - 178) == 1)
    (blockIndex 178, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 178 (by decide)] using hk)
theorem RouteRow179Valid (j : Fin 302) (h : 179 ≤ j.val) :
    let route := (RouteRow179[j.val - 179]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 179, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 179 < 123 := @Nat.sub_lt_sub_right j.val 302 179 h j.isLt
  let k : Fin 123 := ⟨j.val - 179, hj⟩
  have he : 179 + (j.val - 179) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow179OK k
  unfold RouteRow179Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow179[j.val - 179]?.getD default)
    (packedImage 1 RouteRow179Reversals (j.val - 179) == 1)
    (blockIndex 179, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 179 (by decide)] using hk)
theorem RouteRow180Valid (j : Fin 302) (h : 180 ≤ j.val) :
    let route := (RouteRow180[j.val - 180]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 180, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 180 < 122 := @Nat.sub_lt_sub_right j.val 302 180 h j.isLt
  let k : Fin 122 := ⟨j.val - 180, hj⟩
  have he : 180 + (j.val - 180) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow180OK k
  unfold RouteRow180Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow180[j.val - 180]?.getD default)
    (packedImage 1 RouteRow180Reversals (j.val - 180) == 1)
    (blockIndex 180, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 180 (by decide)] using hk)
theorem RouteRow181Valid (j : Fin 302) (h : 181 ≤ j.val) :
    let route := (RouteRow181[j.val - 181]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 181, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 181 < 121 := @Nat.sub_lt_sub_right j.val 302 181 h j.isLt
  let k : Fin 121 := ⟨j.val - 181, hj⟩
  have he : 181 + (j.val - 181) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow181OK k
  unfold RouteRow181Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow181[j.val - 181]?.getD default)
    (packedImage 1 RouteRow181Reversals (j.val - 181) == 1)
    (blockIndex 181, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 181 (by decide)] using hk)
theorem RouteRow182Valid (j : Fin 302) (h : 182 ≤ j.val) :
    let route := (RouteRow182[j.val - 182]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 182, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 182 < 120 := @Nat.sub_lt_sub_right j.val 302 182 h j.isLt
  let k : Fin 120 := ⟨j.val - 182, hj⟩
  have he : 182 + (j.val - 182) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow182OK k
  unfold RouteRow182Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow182[j.val - 182]?.getD default)
    (packedImage 1 RouteRow182Reversals (j.val - 182) == 1)
    (blockIndex 182, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 182 (by decide)] using hk)
theorem RouteRow183Valid (j : Fin 302) (h : 183 ≤ j.val) :
    let route := (RouteRow183[j.val - 183]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 183, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 183 < 119 := @Nat.sub_lt_sub_right j.val 302 183 h j.isLt
  let k : Fin 119 := ⟨j.val - 183, hj⟩
  have he : 183 + (j.val - 183) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow183OK k
  unfold RouteRow183Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow183[j.val - 183]?.getD default)
    (packedImage 1 RouteRow183Reversals (j.val - 183) == 1)
    (blockIndex 183, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 183 (by decide)] using hk)
theorem RouteRow184Valid (j : Fin 302) (h : 184 ≤ j.val) :
    let route := (RouteRow184[j.val - 184]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 184, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 184 < 118 := @Nat.sub_lt_sub_right j.val 302 184 h j.isLt
  let k : Fin 118 := ⟨j.val - 184, hj⟩
  have he : 184 + (j.val - 184) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow184OK k
  unfold RouteRow184Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow184[j.val - 184]?.getD default)
    (packedImage 1 RouteRow184Reversals (j.val - 184) == 1)
    (blockIndex 184, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 184 (by decide)] using hk)
theorem RouteRow185Valid (j : Fin 302) (h : 185 ≤ j.val) :
    let route := (RouteRow185[j.val - 185]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 185, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 185 < 117 := @Nat.sub_lt_sub_right j.val 302 185 h j.isLt
  let k : Fin 117 := ⟨j.val - 185, hj⟩
  have he : 185 + (j.val - 185) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow185OK k
  unfold RouteRow185Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow185[j.val - 185]?.getD default)
    (packedImage 1 RouteRow185Reversals (j.val - 185) == 1)
    (blockIndex 185, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 185 (by decide)] using hk)
theorem RouteRow186Valid (j : Fin 302) (h : 186 ≤ j.val) :
    let route := (RouteRow186[j.val - 186]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 186, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 186 < 116 := @Nat.sub_lt_sub_right j.val 302 186 h j.isLt
  let k : Fin 116 := ⟨j.val - 186, hj⟩
  have he : 186 + (j.val - 186) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow186OK k
  unfold RouteRow186Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow186[j.val - 186]?.getD default)
    (packedImage 1 RouteRow186Reversals (j.val - 186) == 1)
    (blockIndex 186, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 186 (by decide)] using hk)
theorem RouteRow187Valid (j : Fin 302) (h : 187 ≤ j.val) :
    let route := (RouteRow187[j.val - 187]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 187, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 187 < 115 := @Nat.sub_lt_sub_right j.val 302 187 h j.isLt
  let k : Fin 115 := ⟨j.val - 187, hj⟩
  have he : 187 + (j.val - 187) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow187OK k
  unfold RouteRow187Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow187[j.val - 187]?.getD default)
    (packedImage 1 RouteRow187Reversals (j.val - 187) == 1)
    (blockIndex 187, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 187 (by decide)] using hk)
theorem RouteRow188Valid (j : Fin 302) (h : 188 ≤ j.val) :
    let route := (RouteRow188[j.val - 188]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 188, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 188 < 114 := @Nat.sub_lt_sub_right j.val 302 188 h j.isLt
  let k : Fin 114 := ⟨j.val - 188, hj⟩
  have he : 188 + (j.val - 188) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow188OK k
  unfold RouteRow188Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow188[j.val - 188]?.getD default)
    (packedImage 1 RouteRow188Reversals (j.val - 188) == 1)
    (blockIndex 188, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 188 (by decide)] using hk)
theorem RouteRow189Valid (j : Fin 302) (h : 189 ≤ j.val) :
    let route := (RouteRow189[j.val - 189]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 189, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 189 < 113 := @Nat.sub_lt_sub_right j.val 302 189 h j.isLt
  let k : Fin 113 := ⟨j.val - 189, hj⟩
  have he : 189 + (j.val - 189) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow189OK k
  unfold RouteRow189Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow189[j.val - 189]?.getD default)
    (packedImage 1 RouteRow189Reversals (j.val - 189) == 1)
    (blockIndex 189, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 189 (by decide)] using hk)
theorem RouteRow207Valid (j : Fin 302) (h : 207 ≤ j.val) :
    let route := (RouteRow207[j.val - 207]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 207, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 207 < 95 := @Nat.sub_lt_sub_right j.val 302 207 h j.isLt
  let k : Fin 95 := ⟨j.val - 207, hj⟩
  have he : 207 + (j.val - 207) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow207OK k
  unfold RouteRow207Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow207[j.val - 207]?.getD default)
    (packedImage 1 RouteRow207Reversals (j.val - 207) == 1)
    (blockIndex 207, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 207 (by decide)] using hk)
theorem RouteRow209Valid (j : Fin 302) (h : 209 ≤ j.val) :
    let route := (RouteRow209[j.val - 209]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 209, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 209 < 93 := @Nat.sub_lt_sub_right j.val 302 209 h j.isLt
  let k : Fin 93 := ⟨j.val - 209, hj⟩
  have he : 209 + (j.val - 209) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow209OK k
  unfold RouteRow209Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow209[j.val - 209]?.getD default)
    (packedImage 1 RouteRow209Reversals (j.val - 209) == 1)
    (blockIndex 209, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 209 (by decide)] using hk)
theorem RouteRow210Valid (j : Fin 302) (h : 210 ≤ j.val) :
    let route := (RouteRow210[j.val - 210]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 210, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 210 < 92 := @Nat.sub_lt_sub_right j.val 302 210 h j.isLt
  let k : Fin 92 := ⟨j.val - 210, hj⟩
  have he : 210 + (j.val - 210) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow210OK k
  unfold RouteRow210Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow210[j.val - 210]?.getD default)
    (packedImage 1 RouteRow210Reversals (j.val - 210) == 1)
    (blockIndex 210, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 210 (by decide)] using hk)
theorem RouteRow211Valid (j : Fin 302) (h : 211 ≤ j.val) :
    let route := (RouteRow211[j.val - 211]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 211, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 211 < 91 := @Nat.sub_lt_sub_right j.val 302 211 h j.isLt
  let k : Fin 91 := ⟨j.val - 211, hj⟩
  have he : 211 + (j.val - 211) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow211OK k
  unfold RouteRow211Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow211[j.val - 211]?.getD default)
    (packedImage 1 RouteRow211Reversals (j.val - 211) == 1)
    (blockIndex 211, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 211 (by decide)] using hk)
theorem RouteRow212Valid (j : Fin 302) (h : 212 ≤ j.val) :
    let route := (RouteRow212[j.val - 212]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 212, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 212 < 90 := @Nat.sub_lt_sub_right j.val 302 212 h j.isLt
  let k : Fin 90 := ⟨j.val - 212, hj⟩
  have he : 212 + (j.val - 212) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow212OK k
  unfold RouteRow212Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow212[j.val - 212]?.getD default)
    (packedImage 1 RouteRow212Reversals (j.val - 212) == 1)
    (blockIndex 212, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 212 (by decide)] using hk)
theorem RouteRow215Valid (j : Fin 302) (h : 215 ≤ j.val) :
    let route := (RouteRow215[j.val - 215]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 215, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 215 < 87 := @Nat.sub_lt_sub_right j.val 302 215 h j.isLt
  let k : Fin 87 := ⟨j.val - 215, hj⟩
  have he : 215 + (j.val - 215) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow215OK k
  unfold RouteRow215Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow215[j.val - 215]?.getD default)
    (packedImage 1 RouteRow215Reversals (j.val - 215) == 1)
    (blockIndex 215, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 215 (by decide)] using hk)
theorem RouteRow216Valid (j : Fin 302) (h : 216 ≤ j.val) :
    let route := (RouteRow216[j.val - 216]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 216, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 216 < 86 := @Nat.sub_lt_sub_right j.val 302 216 h j.isLt
  let k : Fin 86 := ⟨j.val - 216, hj⟩
  have he : 216 + (j.val - 216) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow216OK k
  unfold RouteRow216Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow216[j.val - 216]?.getD default)
    (packedImage 1 RouteRow216Reversals (j.val - 216) == 1)
    (blockIndex 216, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 216 (by decide)] using hk)
theorem RouteRow218Valid (j : Fin 302) (h : 218 ≤ j.val) :
    let route := (RouteRow218[j.val - 218]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 218, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 218 < 84 := @Nat.sub_lt_sub_right j.val 302 218 h j.isLt
  let k : Fin 84 := ⟨j.val - 218, hj⟩
  have he : 218 + (j.val - 218) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow218OK k
  unfold RouteRow218Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow218[j.val - 218]?.getD default)
    (packedImage 1 RouteRow218Reversals (j.val - 218) == 1)
    (blockIndex 218, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 218 (by decide)] using hk)
theorem RouteRow219Valid (j : Fin 302) (h : 219 ≤ j.val) :
    let route := (RouteRow219[j.val - 219]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 219, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 219 < 83 := @Nat.sub_lt_sub_right j.val 302 219 h j.isLt
  let k : Fin 83 := ⟨j.val - 219, hj⟩
  have he : 219 + (j.val - 219) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow219OK k
  unfold RouteRow219Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow219[j.val - 219]?.getD default)
    (packedImage 1 RouteRow219Reversals (j.val - 219) == 1)
    (blockIndex 219, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 219 (by decide)] using hk)
theorem RouteRow220Valid (j : Fin 302) (h : 220 ≤ j.val) :
    let route := (RouteRow220[j.val - 220]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 220, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 220 < 82 := @Nat.sub_lt_sub_right j.val 302 220 h j.isLt
  let k : Fin 82 := ⟨j.val - 220, hj⟩
  have he : 220 + (j.val - 220) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow220OK k
  unfold RouteRow220Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow220[j.val - 220]?.getD default)
    (packedImage 1 RouteRow220Reversals (j.val - 220) == 1)
    (blockIndex 220, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 220 (by decide)] using hk)
theorem RouteRow221Valid (j : Fin 302) (h : 221 ≤ j.val) :
    let route := (RouteRow221[j.val - 221]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 221, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 221 < 81 := @Nat.sub_lt_sub_right j.val 302 221 h j.isLt
  let k : Fin 81 := ⟨j.val - 221, hj⟩
  have he : 221 + (j.val - 221) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow221OK k
  unfold RouteRow221Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow221[j.val - 221]?.getD default)
    (packedImage 1 RouteRow221Reversals (j.val - 221) == 1)
    (blockIndex 221, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 221 (by decide)] using hk)
theorem RouteRow222Valid (j : Fin 302) (h : 222 ≤ j.val) :
    let route := (RouteRow222[j.val - 222]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 222, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 222 < 80 := @Nat.sub_lt_sub_right j.val 302 222 h j.isLt
  let k : Fin 80 := ⟨j.val - 222, hj⟩
  have he : 222 + (j.val - 222) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow222OK k
  unfold RouteRow222Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow222[j.val - 222]?.getD default)
    (packedImage 1 RouteRow222Reversals (j.val - 222) == 1)
    (blockIndex 222, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 222 (by decide)] using hk)
theorem RouteRow225Valid (j : Fin 302) (h : 225 ≤ j.val) :
    let route := (RouteRow225[j.val - 225]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 225, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 225 < 77 := @Nat.sub_lt_sub_right j.val 302 225 h j.isLt
  let k : Fin 77 := ⟨j.val - 225, hj⟩
  have he : 225 + (j.val - 225) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow225OK k
  unfold RouteRow225Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow225[j.val - 225]?.getD default)
    (packedImage 1 RouteRow225Reversals (j.val - 225) == 1)
    (blockIndex 225, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 225 (by decide)] using hk)
theorem RouteRow226Valid (j : Fin 302) (h : 226 ≤ j.val) :
    let route := (RouteRow226[j.val - 226]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 226, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 226 < 76 := @Nat.sub_lt_sub_right j.val 302 226 h j.isLt
  let k : Fin 76 := ⟨j.val - 226, hj⟩
  have he : 226 + (j.val - 226) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow226OK k
  unfold RouteRow226Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow226[j.val - 226]?.getD default)
    (packedImage 1 RouteRow226Reversals (j.val - 226) == 1)
    (blockIndex 226, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 226 (by decide)] using hk)
theorem RouteRow228Valid (j : Fin 302) (h : 228 ≤ j.val) :
    let route := (RouteRow228[j.val - 228]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 228, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 228 < 74 := @Nat.sub_lt_sub_right j.val 302 228 h j.isLt
  let k : Fin 74 := ⟨j.val - 228, hj⟩
  have he : 228 + (j.val - 228) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow228OK k
  unfold RouteRow228Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow228[j.val - 228]?.getD default)
    (packedImage 1 RouteRow228Reversals (j.val - 228) == 1)
    (blockIndex 228, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 228 (by decide)] using hk)
theorem RouteRow229Valid (j : Fin 302) (h : 229 ≤ j.val) :
    let route := (RouteRow229[j.val - 229]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 229, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 229 < 73 := @Nat.sub_lt_sub_right j.val 302 229 h j.isLt
  let k : Fin 73 := ⟨j.val - 229, hj⟩
  have he : 229 + (j.val - 229) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow229OK k
  unfold RouteRow229Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow229[j.val - 229]?.getD default)
    (packedImage 1 RouteRow229Reversals (j.val - 229) == 1)
    (blockIndex 229, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 229 (by decide)] using hk)
theorem RouteRow230Valid (j : Fin 302) (h : 230 ≤ j.val) :
    let route := (RouteRow230[j.val - 230]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 230, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 230 < 72 := @Nat.sub_lt_sub_right j.val 302 230 h j.isLt
  let k : Fin 72 := ⟨j.val - 230, hj⟩
  have he : 230 + (j.val - 230) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow230OK k
  unfold RouteRow230Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow230[j.val - 230]?.getD default)
    (packedImage 1 RouteRow230Reversals (j.val - 230) == 1)
    (blockIndex 230, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 230 (by decide)] using hk)
theorem RouteRow232Valid (j : Fin 302) (h : 232 ≤ j.val) :
    let route := (RouteRow232[j.val - 232]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 232, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 232 < 70 := @Nat.sub_lt_sub_right j.val 302 232 h j.isLt
  let k : Fin 70 := ⟨j.val - 232, hj⟩
  have he : 232 + (j.val - 232) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow232OK k
  unfold RouteRow232Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow232[j.val - 232]?.getD default)
    (packedImage 1 RouteRow232Reversals (j.val - 232) == 1)
    (blockIndex 232, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 232 (by decide)] using hk)
theorem RouteRow233Valid (j : Fin 302) (h : 233 ≤ j.val) :
    let route := (RouteRow233[j.val - 233]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 233, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 233 < 69 := @Nat.sub_lt_sub_right j.val 302 233 h j.isLt
  let k : Fin 69 := ⟨j.val - 233, hj⟩
  have he : 233 + (j.val - 233) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow233OK k
  unfold RouteRow233Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow233[j.val - 233]?.getD default)
    (packedImage 1 RouteRow233Reversals (j.val - 233) == 1)
    (blockIndex 233, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 233 (by decide)] using hk)
theorem RouteRow234Valid (j : Fin 302) (h : 234 ≤ j.val) :
    let route := (RouteRow234[j.val - 234]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 234, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 234 < 68 := @Nat.sub_lt_sub_right j.val 302 234 h j.isLt
  let k : Fin 68 := ⟨j.val - 234, hj⟩
  have he : 234 + (j.val - 234) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow234OK k
  unfold RouteRow234Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow234[j.val - 234]?.getD default)
    (packedImage 1 RouteRow234Reversals (j.val - 234) == 1)
    (blockIndex 234, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 234 (by decide)] using hk)
theorem RouteRow236Valid (j : Fin 302) (h : 236 ≤ j.val) :
    let route := (RouteRow236[j.val - 236]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 236, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 236 < 66 := @Nat.sub_lt_sub_right j.val 302 236 h j.isLt
  let k : Fin 66 := ⟨j.val - 236, hj⟩
  have he : 236 + (j.val - 236) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow236OK k
  unfold RouteRow236Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow236[j.val - 236]?.getD default)
    (packedImage 1 RouteRow236Reversals (j.val - 236) == 1)
    (blockIndex 236, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 236 (by decide)] using hk)
theorem RouteRow237Valid (j : Fin 302) (h : 237 ≤ j.val) :
    let route := (RouteRow237[j.val - 237]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 237, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 237 < 65 := @Nat.sub_lt_sub_right j.val 302 237 h j.isLt
  let k : Fin 65 := ⟨j.val - 237, hj⟩
  have he : 237 + (j.val - 237) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow237OK k
  unfold RouteRow237Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow237[j.val - 237]?.getD default)
    (packedImage 1 RouteRow237Reversals (j.val - 237) == 1)
    (blockIndex 237, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 237 (by decide)] using hk)
theorem RouteRow238Valid (j : Fin 302) (h : 238 ≤ j.val) :
    let route := (RouteRow238[j.val - 238]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 238, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 238 < 64 := @Nat.sub_lt_sub_right j.val 302 238 h j.isLt
  let k : Fin 64 := ⟨j.val - 238, hj⟩
  have he : 238 + (j.val - 238) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow238OK k
  unfold RouteRow238Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow238[j.val - 238]?.getD default)
    (packedImage 1 RouteRow238Reversals (j.val - 238) == 1)
    (blockIndex 238, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 238 (by decide)] using hk)
theorem RouteRow239Valid (j : Fin 302) (h : 239 ≤ j.val) :
    let route := (RouteRow239[j.val - 239]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 239, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 239 < 63 := @Nat.sub_lt_sub_right j.val 302 239 h j.isLt
  let k : Fin 63 := ⟨j.val - 239, hj⟩
  have he : 239 + (j.val - 239) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow239OK k
  unfold RouteRow239Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow239[j.val - 239]?.getD default)
    (packedImage 1 RouteRow239Reversals (j.val - 239) == 1)
    (blockIndex 239, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 239 (by decide)] using hk)
theorem RouteRow241Valid (j : Fin 302) (h : 241 ≤ j.val) :
    let route := (RouteRow241[j.val - 241]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 241, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 241 < 61 := @Nat.sub_lt_sub_right j.val 302 241 h j.isLt
  let k : Fin 61 := ⟨j.val - 241, hj⟩
  have he : 241 + (j.val - 241) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow241OK k
  unfold RouteRow241Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow241[j.val - 241]?.getD default)
    (packedImage 1 RouteRow241Reversals (j.val - 241) == 1)
    (blockIndex 241, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 241 (by decide)] using hk)
theorem RouteRow242Valid (j : Fin 302) (h : 242 ≤ j.val) :
    let route := (RouteRow242[j.val - 242]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 242, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 242 < 60 := @Nat.sub_lt_sub_right j.val 302 242 h j.isLt
  let k : Fin 60 := ⟨j.val - 242, hj⟩
  have he : 242 + (j.val - 242) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow242OK k
  unfold RouteRow242Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow242[j.val - 242]?.getD default)
    (packedImage 1 RouteRow242Reversals (j.val - 242) == 1)
    (blockIndex 242, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 242 (by decide)] using hk)
theorem RouteRow243Valid (j : Fin 302) (h : 243 ≤ j.val) :
    let route := (RouteRow243[j.val - 243]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 243, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 243 < 59 := @Nat.sub_lt_sub_right j.val 302 243 h j.isLt
  let k : Fin 59 := ⟨j.val - 243, hj⟩
  have he : 243 + (j.val - 243) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow243OK k
  unfold RouteRow243Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow243[j.val - 243]?.getD default)
    (packedImage 1 RouteRow243Reversals (j.val - 243) == 1)
    (blockIndex 243, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 243 (by decide)] using hk)
theorem RouteRow244Valid (j : Fin 302) (h : 244 ≤ j.val) :
    let route := (RouteRow244[j.val - 244]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 244, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 244 < 58 := @Nat.sub_lt_sub_right j.val 302 244 h j.isLt
  let k : Fin 58 := ⟨j.val - 244, hj⟩
  have he : 244 + (j.val - 244) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow244OK k
  unfold RouteRow244Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow244[j.val - 244]?.getD default)
    (packedImage 1 RouteRow244Reversals (j.val - 244) == 1)
    (blockIndex 244, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 244 (by decide)] using hk)
theorem RouteRow245Valid (j : Fin 302) (h : 245 ≤ j.val) :
    let route := (RouteRow245[j.val - 245]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 245, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 245 < 57 := @Nat.sub_lt_sub_right j.val 302 245 h j.isLt
  let k : Fin 57 := ⟨j.val - 245, hj⟩
  have he : 245 + (j.val - 245) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow245OK k
  unfold RouteRow245Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow245[j.val - 245]?.getD default)
    (packedImage 1 RouteRow245Reversals (j.val - 245) == 1)
    (blockIndex 245, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 245 (by decide)] using hk)
theorem RouteRow246Valid (j : Fin 302) (h : 246 ≤ j.val) :
    let route := (RouteRow246[j.val - 246]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 246, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 246 < 56 := @Nat.sub_lt_sub_right j.val 302 246 h j.isLt
  let k : Fin 56 := ⟨j.val - 246, hj⟩
  have he : 246 + (j.val - 246) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow246OK k
  unfold RouteRow246Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow246[j.val - 246]?.getD default)
    (packedImage 1 RouteRow246Reversals (j.val - 246) == 1)
    (blockIndex 246, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 246 (by decide)] using hk)
theorem RouteRow247Valid (j : Fin 302) (h : 247 ≤ j.val) :
    let route := (RouteRow247[j.val - 247]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 247, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 247 < 55 := @Nat.sub_lt_sub_right j.val 302 247 h j.isLt
  let k : Fin 55 := ⟨j.val - 247, hj⟩
  have he : 247 + (j.val - 247) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow247OK k
  unfold RouteRow247Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow247[j.val - 247]?.getD default)
    (packedImage 1 RouteRow247Reversals (j.val - 247) == 1)
    (blockIndex 247, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 247 (by decide)] using hk)
theorem RouteRow248Valid (j : Fin 302) (h : 248 ≤ j.val) :
    let route := (RouteRow248[j.val - 248]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 248, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 248 < 54 := @Nat.sub_lt_sub_right j.val 302 248 h j.isLt
  let k : Fin 54 := ⟨j.val - 248, hj⟩
  have he : 248 + (j.val - 248) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow248OK k
  unfold RouteRow248Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow248[j.val - 248]?.getD default)
    (packedImage 1 RouteRow248Reversals (j.val - 248) == 1)
    (blockIndex 248, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 248 (by decide)] using hk)
theorem RouteRow249Valid (j : Fin 302) (h : 249 ≤ j.val) :
    let route := (RouteRow249[j.val - 249]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 249, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 249 < 53 := @Nat.sub_lt_sub_right j.val 302 249 h j.isLt
  let k : Fin 53 := ⟨j.val - 249, hj⟩
  have he : 249 + (j.val - 249) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow249OK k
  unfold RouteRow249Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow249[j.val - 249]?.getD default)
    (packedImage 1 RouteRow249Reversals (j.val - 249) == 1)
    (blockIndex 249, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 249 (by decide)] using hk)
theorem RouteRow250Valid (j : Fin 302) (h : 250 ≤ j.val) :
    let route := (RouteRow250[j.val - 250]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 250, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 250 < 52 := @Nat.sub_lt_sub_right j.val 302 250 h j.isLt
  let k : Fin 52 := ⟨j.val - 250, hj⟩
  have he : 250 + (j.val - 250) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow250OK k
  unfold RouteRow250Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow250[j.val - 250]?.getD default)
    (packedImage 1 RouteRow250Reversals (j.val - 250) == 1)
    (blockIndex 250, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 250 (by decide)] using hk)
theorem RouteRow251Valid (j : Fin 302) (h : 251 ≤ j.val) :
    let route := (RouteRow251[j.val - 251]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 251, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 251 < 51 := @Nat.sub_lt_sub_right j.val 302 251 h j.isLt
  let k : Fin 51 := ⟨j.val - 251, hj⟩
  have he : 251 + (j.val - 251) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow251OK k
  unfold RouteRow251Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow251[j.val - 251]?.getD default)
    (packedImage 1 RouteRow251Reversals (j.val - 251) == 1)
    (blockIndex 251, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 251 (by decide)] using hk)
theorem RouteRow252Valid (j : Fin 302) (h : 252 ≤ j.val) :
    let route := (RouteRow252[j.val - 252]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 252, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 252 < 50 := @Nat.sub_lt_sub_right j.val 302 252 h j.isLt
  let k : Fin 50 := ⟨j.val - 252, hj⟩
  have he : 252 + (j.val - 252) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow252OK k
  unfold RouteRow252Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow252[j.val - 252]?.getD default)
    (packedImage 1 RouteRow252Reversals (j.val - 252) == 1)
    (blockIndex 252, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 252 (by decide)] using hk)
theorem RouteRow253Valid (j : Fin 302) (h : 253 ≤ j.val) :
    let route := (RouteRow253[j.val - 253]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 253, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 253 < 49 := @Nat.sub_lt_sub_right j.val 302 253 h j.isLt
  let k : Fin 49 := ⟨j.val - 253, hj⟩
  have he : 253 + (j.val - 253) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow253OK k
  unfold RouteRow253Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow253[j.val - 253]?.getD default)
    (packedImage 1 RouteRow253Reversals (j.val - 253) == 1)
    (blockIndex 253, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 253 (by decide)] using hk)
theorem RouteRow254Valid (j : Fin 302) (h : 254 ≤ j.val) :
    let route := (RouteRow254[j.val - 254]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 254, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 254 < 48 := @Nat.sub_lt_sub_right j.val 302 254 h j.isLt
  let k : Fin 48 := ⟨j.val - 254, hj⟩
  have he : 254 + (j.val - 254) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow254OK k
  unfold RouteRow254Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow254[j.val - 254]?.getD default)
    (packedImage 1 RouteRow254Reversals (j.val - 254) == 1)
    (blockIndex 254, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 254 (by decide)] using hk)
theorem RouteRow255Valid (j : Fin 302) (h : 255 ≤ j.val) :
    let route := (RouteRow255[j.val - 255]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 255, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 255 < 47 := @Nat.sub_lt_sub_right j.val 302 255 h j.isLt
  let k : Fin 47 := ⟨j.val - 255, hj⟩
  have he : 255 + (j.val - 255) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow255OK k
  unfold RouteRow255Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow255[j.val - 255]?.getD default)
    (packedImage 1 RouteRow255Reversals (j.val - 255) == 1)
    (blockIndex 255, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 255 (by decide)] using hk)
theorem RouteRow256Valid (j : Fin 302) (h : 256 ≤ j.val) :
    let route := (RouteRow256[j.val - 256]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 256, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 256 < 46 := @Nat.sub_lt_sub_right j.val 302 256 h j.isLt
  let k : Fin 46 := ⟨j.val - 256, hj⟩
  have he : 256 + (j.val - 256) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow256OK k
  unfold RouteRow256Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow256[j.val - 256]?.getD default)
    (packedImage 1 RouteRow256Reversals (j.val - 256) == 1)
    (blockIndex 256, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 256 (by decide)] using hk)
theorem RouteRow257Valid (j : Fin 302) (h : 257 ≤ j.val) :
    let route := (RouteRow257[j.val - 257]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 257, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 257 < 45 := @Nat.sub_lt_sub_right j.val 302 257 h j.isLt
  let k : Fin 45 := ⟨j.val - 257, hj⟩
  have he : 257 + (j.val - 257) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow257OK k
  unfold RouteRow257Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow257[j.val - 257]?.getD default)
    (packedImage 1 RouteRow257Reversals (j.val - 257) == 1)
    (blockIndex 257, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 257 (by decide)] using hk)
theorem RouteRow258Valid (j : Fin 302) (h : 258 ≤ j.val) :
    let route := (RouteRow258[j.val - 258]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 258, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 258 < 44 := @Nat.sub_lt_sub_right j.val 302 258 h j.isLt
  let k : Fin 44 := ⟨j.val - 258, hj⟩
  have he : 258 + (j.val - 258) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow258OK k
  unfold RouteRow258Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow258[j.val - 258]?.getD default)
    (packedImage 1 RouteRow258Reversals (j.val - 258) == 1)
    (blockIndex 258, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 258 (by decide)] using hk)
theorem RouteRow259Valid (j : Fin 302) (h : 259 ≤ j.val) :
    let route := (RouteRow259[j.val - 259]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 259, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 259 < 43 := @Nat.sub_lt_sub_right j.val 302 259 h j.isLt
  let k : Fin 43 := ⟨j.val - 259, hj⟩
  have he : 259 + (j.val - 259) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow259OK k
  unfold RouteRow259Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow259[j.val - 259]?.getD default)
    (packedImage 1 RouteRow259Reversals (j.val - 259) == 1)
    (blockIndex 259, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 259 (by decide)] using hk)
theorem RouteRow260Valid (j : Fin 302) (h : 260 ≤ j.val) :
    let route := (RouteRow260[j.val - 260]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 260, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 260 < 42 := @Nat.sub_lt_sub_right j.val 302 260 h j.isLt
  let k : Fin 42 := ⟨j.val - 260, hj⟩
  have he : 260 + (j.val - 260) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow260OK k
  unfold RouteRow260Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow260[j.val - 260]?.getD default)
    (packedImage 1 RouteRow260Reversals (j.val - 260) == 1)
    (blockIndex 260, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 260 (by decide)] using hk)
theorem RouteRow261Valid (j : Fin 302) (h : 261 ≤ j.val) :
    let route := (RouteRow261[j.val - 261]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 261, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 261 < 41 := @Nat.sub_lt_sub_right j.val 302 261 h j.isLt
  let k : Fin 41 := ⟨j.val - 261, hj⟩
  have he : 261 + (j.val - 261) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow261OK k
  unfold RouteRow261Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow261[j.val - 261]?.getD default)
    (packedImage 1 RouteRow261Reversals (j.val - 261) == 1)
    (blockIndex 261, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 261 (by decide)] using hk)
theorem RouteRow281Valid (j : Fin 302) (h : 281 ≤ j.val) :
    let route := (RouteRow281[j.val - 281]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 281, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 281 < 21 := @Nat.sub_lt_sub_right j.val 302 281 h j.isLt
  let k : Fin 21 := ⟨j.val - 281, hj⟩
  have he : 281 + (j.val - 281) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow281OK k
  unfold RouteRow281Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow281[j.val - 281]?.getD default)
    (packedImage 1 RouteRow281Reversals (j.val - 281) == 1)
    (blockIndex 281, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 281 (by decide)] using hk)
theorem RouteRow283Valid (j : Fin 302) (h : 283 ≤ j.val) :
    let route := (RouteRow283[j.val - 283]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 283, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 283 < 19 := @Nat.sub_lt_sub_right j.val 302 283 h j.isLt
  let k : Fin 19 := ⟨j.val - 283, hj⟩
  have he : 283 + (j.val - 283) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow283OK k
  unfold RouteRow283Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow283[j.val - 283]?.getD default)
    (packedImage 1 RouteRow283Reversals (j.val - 283) == 1)
    (blockIndex 283, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 283 (by decide)] using hk)
theorem RouteRow284Valid (j : Fin 302) (h : 284 ≤ j.val) :
    let route := (RouteRow284[j.val - 284]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 284, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 284 < 18 := @Nat.sub_lt_sub_right j.val 302 284 h j.isLt
  let k : Fin 18 := ⟨j.val - 284, hj⟩
  have he : 284 + (j.val - 284) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow284OK k
  unfold RouteRow284Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow284[j.val - 284]?.getD default)
    (packedImage 1 RouteRow284Reversals (j.val - 284) == 1)
    (blockIndex 284, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 284 (by decide)] using hk)
theorem RouteRow285Valid (j : Fin 302) (h : 285 ≤ j.val) :
    let route := (RouteRow285[j.val - 285]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 285, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 285 < 17 := @Nat.sub_lt_sub_right j.val 302 285 h j.isLt
  let k : Fin 17 := ⟨j.val - 285, hj⟩
  have he : 285 + (j.val - 285) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow285OK k
  unfold RouteRow285Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow285[j.val - 285]?.getD default)
    (packedImage 1 RouteRow285Reversals (j.val - 285) == 1)
    (blockIndex 285, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 285 (by decide)] using hk)
theorem RouteRow286Valid (j : Fin 302) (h : 286 ≤ j.val) :
    let route := (RouteRow286[j.val - 286]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 286, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 286 < 16 := @Nat.sub_lt_sub_right j.val 302 286 h j.isLt
  let k : Fin 16 := ⟨j.val - 286, hj⟩
  have he : 286 + (j.val - 286) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow286OK k
  unfold RouteRow286Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow286[j.val - 286]?.getD default)
    (packedImage 1 RouteRow286Reversals (j.val - 286) == 1)
    (blockIndex 286, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 286 (by decide)] using hk)
theorem RouteRow289Valid (j : Fin 302) (h : 289 ≤ j.val) :
    let route := (RouteRow289[j.val - 289]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 289, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 289 < 13 := @Nat.sub_lt_sub_right j.val 302 289 h j.isLt
  let k : Fin 13 := ⟨j.val - 289, hj⟩
  have he : 289 + (j.val - 289) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow289OK k
  unfold RouteRow289Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow289[j.val - 289]?.getD default)
    (packedImage 1 RouteRow289Reversals (j.val - 289) == 1)
    (blockIndex 289, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 289 (by decide)] using hk)
theorem RouteRow290Valid (j : Fin 302) (h : 290 ≤ j.val) :
    let route := (RouteRow290[j.val - 290]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 290, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 290 < 12 := @Nat.sub_lt_sub_right j.val 302 290 h j.isLt
  let k : Fin 12 := ⟨j.val - 290, hj⟩
  have he : 290 + (j.val - 290) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow290OK k
  unfold RouteRow290Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow290[j.val - 290]?.getD default)
    (packedImage 1 RouteRow290Reversals (j.val - 290) == 1)
    (blockIndex 290, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 290 (by decide)] using hk)
theorem RouteRow291Valid (j : Fin 302) (h : 291 ≤ j.val) :
    let route := (RouteRow291[j.val - 291]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 291, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 291 < 11 := @Nat.sub_lt_sub_right j.val 302 291 h j.isLt
  let k : Fin 11 := ⟨j.val - 291, hj⟩
  have he : 291 + (j.val - 291) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow291OK k
  unfold RouteRow291Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow291[j.val - 291]?.getD default)
    (packedImage 1 RouteRow291Reversals (j.val - 291) == 1)
    (blockIndex 291, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 291 (by decide)] using hk)
theorem RouteRow293Valid (j : Fin 302) (h : 293 ≤ j.val) :
    let route := (RouteRow293[j.val - 293]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 293, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 293 < 9 := @Nat.sub_lt_sub_right j.val 302 293 h j.isLt
  let k : Fin 9 := ⟨j.val - 293, hj⟩
  have he : 293 + (j.val - 293) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow293OK k
  unfold RouteRow293Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow293[j.val - 293]?.getD default)
    (packedImage 1 RouteRow293Reversals (j.val - 293) == 1)
    (blockIndex 293, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 293 (by decide)] using hk)
theorem RouteRow294Valid (j : Fin 302) (h : 294 ≤ j.val) :
    let route := (RouteRow294[j.val - 294]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 294, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 294 < 8 := @Nat.sub_lt_sub_right j.val 302 294 h j.isLt
  let k : Fin 8 := ⟨j.val - 294, hj⟩
  have he : 294 + (j.val - 294) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow294OK k
  unfold RouteRow294Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow294[j.val - 294]?.getD default)
    (packedImage 1 RouteRow294Reversals (j.val - 294) == 1)
    (blockIndex 294, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 294 (by decide)] using hk)
theorem RouteRow295Valid (j : Fin 302) (h : 295 ≤ j.val) :
    let route := (RouteRow295[j.val - 295]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 295, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 295 < 7 := @Nat.sub_lt_sub_right j.val 302 295 h j.isLt
  let k : Fin 7 := ⟨j.val - 295, hj⟩
  have he : 295 + (j.val - 295) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow295OK k
  unfold RouteRow295Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow295[j.val - 295]?.getD default)
    (packedImage 1 RouteRow295Reversals (j.val - 295) == 1)
    (blockIndex 295, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 295 (by decide)] using hk)
theorem RouteRow296Valid (j : Fin 302) (h : 296 ≤ j.val) :
    let route := (RouteRow296[j.val - 296]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 296, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 296 < 6 := @Nat.sub_lt_sub_right j.val 302 296 h j.isLt
  let k : Fin 6 := ⟨j.val - 296, hj⟩
  have he : 296 + (j.val - 296) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow296OK k
  unfold RouteRow296Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow296[j.val - 296]?.getD default)
    (packedImage 1 RouteRow296Reversals (j.val - 296) == 1)
    (blockIndex 296, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 296 (by decide)] using hk)
theorem RouteRow297Valid (j : Fin 302) (h : 297 ≤ j.val) :
    let route := (RouteRow297[j.val - 297]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 297, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 297 < 5 := @Nat.sub_lt_sub_right j.val 302 297 h j.isLt
  let k : Fin 5 := ⟨j.val - 297, hj⟩
  have he : 297 + (j.val - 297) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow297OK k
  unfold RouteRow297Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow297[j.val - 297]?.getD default)
    (packedImage 1 RouteRow297Reversals (j.val - 297) == 1)
    (blockIndex 297, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 297 (by decide)] using hk)
theorem RouteRow300Valid (j : Fin 302) (h : 300 ≤ j.val) :
    let route := (RouteRow300[j.val - 300]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 300, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 300 < 2 := @Nat.sub_lt_sub_right j.val 302 300 h j.isLt
  let k : Fin 2 := ⟨j.val - 300, hj⟩
  have he : 300 + (j.val - 300) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow300OK k
  unfold RouteRow300Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow300[j.val - 300]?.getD default)
    (packedImage 1 RouteRow300Reversals (j.val - 300) == 1)
    (blockIndex 300, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 300 (by decide)] using hk)
theorem RouteRow301Valid (j : Fin 302) (h : 301 ≤ j.val) :
    let route := (RouteRow301[j.val - 301]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 301, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 301 < 1 := @Nat.sub_lt_sub_right j.val 302 301 h j.isLt
  let k : Fin 1 := ⟨j.val - 301, hj⟩
  have he : 301 + (j.val - 301) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow301OK k
  unfold RouteRow301Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow301[j.val - 301]?.getD default)
    (packedImage 1 RouteRow301Reversals (j.val - 301) == 1)
    (blockIndex 301, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 301 (by decide)] using hk)

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 302) : Fin 182 × List (Fin 1) :=
  (if i.val < 151 then (if i.val < 75 then (if i.val < 37 then (if i.val < 18 then (if i.val < 9
    then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (0, []) else (0, [0])) else
    (if i.val < 3 then (1, []) else (2, []))) else (if i.val < 6 then (if i.val < 5 then (3, [])
    else (3, [0])) else (if i.val < 7 then (4, []) else (if i.val < 8 then (5, []) else (4, [0
    ]))))) else (if i.val < 13 then (if i.val < 11 then (if i.val < 10 then (5, [0]) else (6, [
    ])) else (if i.val < 12 then (7, []) else (8, []))) else (if i.val < 15 then (if i.val < 14
    then (9, []) else (10, [])) else (if i.val < 16 then (11, []) else (if i.val < 17 then (12,
    []) else (11, [0])))))) else (if i.val < 27 then (if i.val < 22 then (if i.val < 20 then (if
    i.val < 19 then (12, [0]) else (13, [])) else (if i.val < 21 then (14, []) else (15, [])))
    else (if i.val < 24 then (if i.val < 23 then (16, []) else (17, [])) else (if i.val < 25
    then (18, []) else (if i.val < 26 then (19, []) else (20, []))))) else (if i.val < 32 then
    (if i.val < 29 then (if i.val < 28 then (21, []) else (22, [])) else (if i.val < 30 then
    (23, []) else (if i.val < 31 then (24, []) else (25, [])))) else (if i.val < 34 then (if
    i.val < 33 then (26, []) else (27, [])) else (if i.val < 35 then (28, []) else (if i.val <
    36 then (29, []) else (30, []))))))) else (if i.val < 56 then (if i.val < 46 then (if i.val
    < 41 then (if i.val < 39 then (if i.val < 38 then (31, []) else (32, [])) else (if i.val <
    40 then (33, []) else (15, [0]))) else (if i.val < 43 then (if i.val < 42 then (16, [0])
    else (13, [0])) else (if i.val < 44 then (14, [0]) else (if i.val < 45 then (17, [0]) else
    (18, [0]))))) else (if i.val < 51 then (if i.val < 48 then (if i.val < 47 then (19, [0])
    else (20, [0])) else (if i.val < 49 then (24, [0]) else (if i.val < 50 then (25, [0]) else
    (21, [0])))) else (if i.val < 53 then (if i.val < 52 then (22, [0]) else (23, [0])) else (if
    i.val < 54 then (27, [0]) else (if i.val < 55 then (26, [0]) else (28, [0])))))) else (if
    i.val < 65 then (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then (29, [0]) else
    (30, [0])) else (if i.val < 59 then (33, [0]) else (31, [0]))) else (if i.val < 62 then (if
    i.val < 61 then (32, [0]) else (34, [])) else (if i.val < 63 then (34, [0]) else (if i.val <
    64 then (35, []) else (36, []))))) else (if i.val < 70 then (if i.val < 67 then (if i.val <
    66 then (37, []) else (38, [])) else (if i.val < 68 then (37, [0]) else (if i.val < 69 then
    (38, [0]) else (39, [])))) else (if i.val < 72 then (if i.val < 71 then (39, [0]) else (40,
    [])) else (if i.val < 73 then (41, []) else (if i.val < 74 then (42, []) else (43, [
    ])))))))) else (if i.val < 113 then (if i.val < 94 then (if i.val < 84 then (if i.val < 79
    then (if i.val < 77 then (if i.val < 76 then (44, []) else (43, [0])) else (if i.val < 78
    then (44, [0]) else (45, []))) else (if i.val < 81 then (if i.val < 80 then (46, []) else
    (45, [0])) else (if i.val < 82 then (46, [0]) else (if i.val < 83 then (47, []) else (48, [
    ]))))) else (if i.val < 89 then (if i.val < 86 then (if i.val < 85 then (49, []) else (50, [
    ])) else (if i.val < 87 then (51, []) else (if i.val < 88 then (52, []) else (51, [0]))))
    else (if i.val < 91 then (if i.val < 90 then (52, [0]) else (53, [])) else (if i.val < 92
    then (54, []) else (if i.val < 93 then (54, [0]) else (55, [])))))) else (if i.val < 103
    then (if i.val < 98 then (if i.val < 96 then (if i.val < 95 then (56, []) else (57, []))
    else (if i.val < 97 then (58, []) else (58, [0]))) else (if i.val < 100 then (if i.val < 99
    then (59, []) else (60, [])) else (if i.val < 101 then (61, []) else (if i.val < 102 then
    (62, []) else (63, []))))) else (if i.val < 108 then (if i.val < 105 then (if i.val < 104
    then (64, []) else (65, [])) else (if i.val < 106 then (66, []) else (if i.val < 107 then
    (67, []) else (68, [])))) else (if i.val < 110 then (if i.val < 109 then (69, []) else (70,
    [])) else (if i.val < 111 then (71, []) else (if i.val < 112 then (72, []) else (73, [
    ]))))))) else (if i.val < 132 then (if i.val < 122 then (if i.val < 117 then (if i.val < 115
    then (if i.val < 114 then (74, []) else (75, [])) else (if i.val < 116 then (76, []) else
    (61, [0]))) else (if i.val < 119 then (if i.val < 118 then (60, [0]) else (62, [0])) else
    (if i.val < 120 then (63, [0]) else (if i.val < 121 then (66, [0]) else (64, [0]))))) else
    (if i.val < 127 then (if i.val < 124 then (if i.val < 123 then (65, [0]) else (67, [0]))
    else (if i.val < 125 then (69, [0]) else (if i.val < 126 then (68, [0]) else (70, [0]))))
    else (if i.val < 129 then (if i.val < 128 then (71, [0]) else (72, [0])) else (if i.val <
    130 then (75, [0]) else (if i.val < 131 then (73, [0]) else (74, [0])))))) else (if i.val <
    141 then (if i.val < 136 then (if i.val < 134 then (if i.val < 133 then (76, [0]) else (77,
    [])) else (if i.val < 135 then (77, [0]) else (78, []))) else (if i.val < 138 then (if i.val
    < 137 then (79, []) else (80, [])) else (if i.val < 139 then (81, []) else (if i.val < 140
    then (80, [0]) else (81, [0]))))) else (if i.val < 146 then (if i.val < 143 then (if i.val <
    142 then (82, []) else (83, [])) else (if i.val < 144 then (83, [0]) else (if i.val < 145
    then (84, []) else (85, [])))) else (if i.val < 148 then (if i.val < 147 then (86, []) else
    (87, [])) else (if i.val < 149 then (88, []) else (if i.val < 150 then (87, [0]) else (88, [
    0]))))))))) else (if i.val < 226 then (if i.val < 188 then (if i.val < 169 then (if i.val <
    160 then (if i.val < 155 then (if i.val < 153 then (if i.val < 152 then (89, []) else (90, [
    ])) else (if i.val < 154 then (91, []) else (90, [0]))) else (if i.val < 157 then (if i.val
    < 156 then (91, [0]) else (92, [])) else (if i.val < 158 then (93, []) else (if i.val < 159
    then (94, []) else (95, []))))) else (if i.val < 164 then (if i.val < 162 then (if i.val <
    161 then (96, []) else (97, [])) else (if i.val < 163 then (96, [0]) else (97, [0]))) else
    (if i.val < 166 then (if i.val < 165 then (98, []) else (99, [])) else (if i.val < 167 then
    (99, [0]) else (if i.val < 168 then (100, []) else (101, [])))))) else (if i.val < 178 then
    (if i.val < 173 then (if i.val < 171 then (if i.val < 170 then (102, []) else (103, []))
    else (if i.val < 172 then (103, [0]) else (104, []))) else (if i.val < 175 then (if i.val <
    174 then (105, []) else (106, [])) else (if i.val < 176 then (107, []) else (if i.val < 177
    then (108, []) else (109, []))))) else (if i.val < 183 then (if i.val < 180 then (if i.val <
    179 then (110, []) else (111, [])) else (if i.val < 181 then (112, []) else (if i.val < 182
    then (113, []) else (114, [])))) else (if i.val < 185 then (if i.val < 184 then (115, [])
    else (116, [])) else (if i.val < 186 then (117, []) else (if i.val < 187 then (118, []) else
    (119, []))))))) else (if i.val < 207 then (if i.val < 197 then (if i.val < 192 then (if
    i.val < 190 then (if i.val < 189 then (120, []) else (121, [])) else (if i.val < 191 then
    (106, [0]) else (105, [0]))) else (if i.val < 194 then (if i.val < 193 then (107, [0]) else
    (108, [0])) else (if i.val < 195 then (111, [0]) else (if i.val < 196 then (109, [0]) else
    (110, [0]))))) else (if i.val < 202 then (if i.val < 199 then (if i.val < 198 then (112, [0
    ]) else (114, [0])) else (if i.val < 200 then (113, [0]) else (if i.val < 201 then (115, [0
    ]) else (116, [0])))) else (if i.val < 204 then (if i.val < 203 then (117, [0]) else (120, [
    0])) else (if i.val < 205 then (118, [0]) else (if i.val < 206 then (119, [0]) else (121, [0
    ])))))) else (if i.val < 216 then (if i.val < 211 then (if i.val < 209 then (if i.val < 208
    then (122, []) else (122, [0])) else (if i.val < 210 then (123, []) else (124, []))) else
    (if i.val < 213 then (if i.val < 212 then (125, []) else (126, [])) else (if i.val < 214
    then (125, [0]) else (if i.val < 215 then (126, [0]) else (127, []))))) else (if i.val < 221
    then (if i.val < 218 then (if i.val < 217 then (128, []) else (128, [0])) else (if i.val <
    219 then (129, []) else (if i.val < 220 then (130, []) else (131, [])))) else (if i.val <
    223 then (if i.val < 222 then (132, []) else (133, [])) else (if i.val < 224 then (132, [0])
    else (if i.val < 225 then (133, [0]) else (134, [])))))))) else (if i.val < 264 then (if
    i.val < 245 then (if i.val < 235 then (if i.val < 230 then (if i.val < 228 then (if i.val <
    227 then (135, []) else (135, [0])) else (if i.val < 229 then (136, []) else (137, [])))
    else (if i.val < 232 then (if i.val < 231 then (138, []) else (138, [0])) else (if i.val <
    233 then (139, []) else (if i.val < 234 then (140, []) else (141, []))))) else (if i.val <
    240 then (if i.val < 237 then (if i.val < 236 then (141, [0]) else (142, [])) else (if i.val
    < 238 then (143, []) else (if i.val < 239 then (144, []) else (145, [])))) else (if i.val <
    242 then (if i.val < 241 then (145, [0]) else (146, [])) else (if i.val < 243 then (147, [])
    else (if i.val < 244 then (148, []) else (149, [])))))) else (if i.val < 254 then (if i.val
    < 249 then (if i.val < 247 then (if i.val < 246 then (150, []) else (151, [])) else (if
    i.val < 248 then (152, []) else (153, []))) else (if i.val < 251 then (if i.val < 250 then
    (154, []) else (155, [])) else (if i.val < 252 then (156, []) else (if i.val < 253 then
    (157, []) else (158, []))))) else (if i.val < 259 then (if i.val < 256 then (if i.val < 255
    then (159, []) else (160, [])) else (if i.val < 257 then (161, []) else (if i.val < 258 then
    (162, []) else (163, [])))) else (if i.val < 261 then (if i.val < 260 then (164, []) else
    (165, [])) else (if i.val < 262 then (166, []) else (if i.val < 263 then (149, [0]) else
    (148, [0]))))))) else (if i.val < 283 then (if i.val < 273 then (if i.val < 268 then (if
    i.val < 266 then (if i.val < 265 then (150, [0]) else (151, [0])) else (if i.val < 267 then
    (154, [0]) else (152, [0]))) else (if i.val < 270 then (if i.val < 269 then (153, [0]) else
    (155, [0])) else (if i.val < 271 then (156, [0]) else (if i.val < 272 then (158, [0]) else
    (157, [0]))))) else (if i.val < 278 then (if i.val < 275 then (if i.val < 274 then (159, [0
    ]) else (160, [0])) else (if i.val < 276 then (161, [0]) else (if i.val < 277 then (164, [0
    ]) else (162, [0])))) else (if i.val < 280 then (if i.val < 279 then (163, [0]) else (165, [
    0])) else (if i.val < 281 then (166, [0]) else (if i.val < 282 then (167, []) else (167, [0
    ])))))) else (if i.val < 292 then (if i.val < 287 then (if i.val < 285 then (if i.val < 284
    then (168, []) else (169, [])) else (if i.val < 286 then (170, []) else (171, []))) else (if
    i.val < 289 then (if i.val < 288 then (170, [0]) else (171, [0])) else (if i.val < 290 then
    (172, []) else (if i.val < 291 then (173, []) else (174, []))))) else (if i.val < 297 then
    (if i.val < 294 then (if i.val < 293 then (174, [0]) else (175, [])) else (if i.val < 295
    then (176, []) else (if i.val < 296 then (177, []) else (178, [])))) else (if i.val < 299
    then (if i.val < 298 then (179, []) else (178, [0])) else (if i.val < 300 then (179, [0])
    else (if i.val < 301 then (180, []) else (181, []))))))))))

local notation "baseIndex" => Fin.ofNat _

/-- The base flag positions from which row routes begin. -/
def bases (i : Fin 182) : Fin 302 :=
  (if i.val < 91 then (if i.val < 45 then (if i.val < 22 then (if i.val < 11 then (if i.val < 5
    then (if i.val < 2 then (if i.val < 1 then baseIndex 0 else baseIndex 2) else (if i.val <
    3 then baseIndex 3 else (if i.val < 4 then baseIndex 4 else baseIndex 6))) else (if i.val
    < 8 then (if i.val < 6 then baseIndex 7 else (if i.val < 7 then baseIndex 10 else
    baseIndex 11)) else (if i.val < 9 then baseIndex 12 else (if i.val < 10 then baseIndex 13
    else baseIndex 14)))) else (if i.val < 16 then (if i.val < 13 then (if i.val < 12 then
    baseIndex 15 else baseIndex 16) else (if i.val < 14 then baseIndex 19 else (if i.val < 15
    then baseIndex 20 else baseIndex 21))) else (if i.val < 19 then (if i.val < 17 then
    baseIndex 22 else (if i.val < 18 then baseIndex 23 else baseIndex 24)) else (if i.val <
    20 then baseIndex 25 else (if i.val < 21 then baseIndex 26 else baseIndex 27))))) else
    (if i.val < 33 then (if i.val < 27 then (if i.val < 24 then (if i.val < 23 then baseIndex
    28 else baseIndex 29) else (if i.val < 25 then baseIndex 30 else (if i.val < 26 then
    baseIndex 31 else baseIndex 32))) else (if i.val < 30 then (if i.val < 28 then baseIndex
    33 else (if i.val < 29 then baseIndex 34 else baseIndex 35)) else (if i.val < 31 then
    baseIndex 36 else (if i.val < 32 then baseIndex 37 else baseIndex 38)))) else (if i.val <
    39 then (if i.val < 36 then (if i.val < 34 then baseIndex 39 else (if i.val < 35 then
    baseIndex 61 else baseIndex 63)) else (if i.val < 37 then baseIndex 64 else (if i.val <
    38 then baseIndex 65 else baseIndex 66))) else (if i.val < 42 then (if i.val < 40 then
    baseIndex 69 else (if i.val < 41 then baseIndex 71 else baseIndex 72)) else (if i.val <
    43 then baseIndex 73 else (if i.val < 44 then baseIndex 74 else baseIndex 75)))))) else
    (if i.val < 68 then (if i.val < 56 then (if i.val < 50 then (if i.val < 47 then (if i.val <
    46 then baseIndex 78 else baseIndex 79) else (if i.val < 48 then baseIndex 82 else (if
    i.val < 49 then baseIndex 83 else baseIndex 84))) else (if i.val < 53 then (if i.val < 51
    then baseIndex 85 else (if i.val < 52 then baseIndex 86 else baseIndex 87)) else (if
    i.val < 54 then baseIndex 90 else (if i.val < 55 then baseIndex 91 else baseIndex 93))))
    else (if i.val < 62 then (if i.val < 59 then (if i.val < 57 then baseIndex 94 else (if
    i.val < 58 then baseIndex 95 else baseIndex 96)) else (if i.val < 60 then baseIndex 98
    else (if i.val < 61 then baseIndex 99 else baseIndex 100))) else (if i.val < 65 then (if
    i.val < 63 then baseIndex 101 else (if i.val < 64 then baseIndex 102 else baseIndex 103))
    else (if i.val < 66 then baseIndex 104 else (if i.val < 67 then baseIndex 105 else
    baseIndex 106))))) else (if i.val < 79 then (if i.val < 73 then (if i.val < 70 then (if
    i.val < 69 then baseIndex 107 else baseIndex 108) else (if i.val < 71 then baseIndex 109
    else (if i.val < 72 then baseIndex 110 else baseIndex 111))) else (if i.val < 76 then (if
    i.val < 74 then baseIndex 112 else (if i.val < 75 then baseIndex 113 else baseIndex 114))
    else (if i.val < 77 then baseIndex 115 else (if i.val < 78 then baseIndex 133 else
    baseIndex 135)))) else (if i.val < 85 then (if i.val < 82 then (if i.val < 80 then
    baseIndex 136 else (if i.val < 81 then baseIndex 137 else baseIndex 138)) else (if i.val
    < 83 then baseIndex 141 else (if i.val < 84 then baseIndex 142 else baseIndex 144))) else
    (if i.val < 88 then (if i.val < 86 then baseIndex 145 else (if i.val < 87 then baseIndex
    146 else baseIndex 147)) else (if i.val < 89 then baseIndex 148 else (if i.val < 90 then
    baseIndex 151 else baseIndex 152))))))) else (if i.val < 136 then (if i.val < 113 then (if
    i.val < 102 then (if i.val < 96 then (if i.val < 93 then (if i.val < 92 then baseIndex 153
    else baseIndex 156) else (if i.val < 94 then baseIndex 157 else (if i.val < 95 then
    baseIndex 158 else baseIndex 159))) else (if i.val < 99 then (if i.val < 97 then
    baseIndex 160 else (if i.val < 98 then baseIndex 161 else baseIndex 164)) else (if i.val
    < 100 then baseIndex 165 else (if i.val < 101 then baseIndex 167 else baseIndex 168))))
    else (if i.val < 107 then (if i.val < 104 then (if i.val < 103 then baseIndex 169 else
    baseIndex 170) else (if i.val < 105 then baseIndex 172 else (if i.val < 106 then
    baseIndex 173 else baseIndex 174))) else (if i.val < 110 then (if i.val < 108 then
    baseIndex 175 else (if i.val < 109 then baseIndex 176 else baseIndex 177)) else (if i.val
    < 111 then baseIndex 178 else (if i.val < 112 then baseIndex 179 else baseIndex 180)))))
    else (if i.val < 124 then (if i.val < 118 then (if i.val < 115 then (if i.val < 114 then
    baseIndex 181 else baseIndex 182) else (if i.val < 116 then baseIndex 183 else (if i.val
    < 117 then baseIndex 184 else baseIndex 185))) else (if i.val < 121 then (if i.val < 119
    then baseIndex 186 else (if i.val < 120 then baseIndex 187 else baseIndex 188)) else (if
    i.val < 122 then baseIndex 189 else (if i.val < 123 then baseIndex 207 else baseIndex
    209)))) else (if i.val < 130 then (if i.val < 127 then (if i.val < 125 then baseIndex 210
    else (if i.val < 126 then baseIndex 211 else baseIndex 212)) else (if i.val < 128 then
    baseIndex 215 else (if i.val < 129 then baseIndex 216 else baseIndex 218))) else (if
    i.val < 133 then (if i.val < 131 then baseIndex 219 else (if i.val < 132 then baseIndex
    220 else baseIndex 221)) else (if i.val < 134 then baseIndex 222 else (if i.val < 135 then
    baseIndex 225 else baseIndex 226)))))) else (if i.val < 159 then (if i.val < 147 then (if
    i.val < 141 then (if i.val < 138 then (if i.val < 137 then baseIndex 228 else baseIndex
    229) else (if i.val < 139 then baseIndex 230 else (if i.val < 140 then baseIndex 232 else
    baseIndex 233))) else (if i.val < 144 then (if i.val < 142 then baseIndex 234 else (if
    i.val < 143 then baseIndex 236 else baseIndex 237)) else (if i.val < 145 then baseIndex
    238 else (if i.val < 146 then baseIndex 239 else baseIndex 241)))) else (if i.val < 153
    then (if i.val < 150 then (if i.val < 148 then baseIndex 242 else (if i.val < 149 then
    baseIndex 243 else baseIndex 244)) else (if i.val < 151 then baseIndex 245 else (if i.val
    < 152 then baseIndex 246 else baseIndex 247))) else (if i.val < 156 then (if i.val < 154
    then baseIndex 248 else (if i.val < 155 then baseIndex 249 else baseIndex 250)) else (if
    i.val < 157 then baseIndex 251 else (if i.val < 158 then baseIndex 252 else baseIndex
    253))))) else (if i.val < 170 then (if i.val < 164 then (if i.val < 161 then (if i.val < 160
    then baseIndex 254 else baseIndex 255) else (if i.val < 162 then baseIndex 256 else (if
    i.val < 163 then baseIndex 257 else baseIndex 258))) else (if i.val < 167 then (if i.val <
    165 then baseIndex 259 else (if i.val < 166 then baseIndex 260 else baseIndex 261)) else
    (if i.val < 168 then baseIndex 281 else (if i.val < 169 then baseIndex 283 else baseIndex
    284)))) else (if i.val < 176 then (if i.val < 173 then (if i.val < 171 then baseIndex 285
    else (if i.val < 172 then baseIndex 286 else baseIndex 289)) else (if i.val < 174 then
    baseIndex 290 else (if i.val < 175 then baseIndex 291 else baseIndex 293))) else (if
    i.val < 179 then (if i.val < 177 then baseIndex 294 else (if i.val < 178 then baseIndex
    295 else baseIndex 296)) else (if i.val < 180 then baseIndex 297 else (if i.val < 181 then
    baseIndex 300 else baseIndex 301))))))))

/-- The base flag position of the selected flag's row route. -/
def firstBase (i : Fin 302) : Fin 302 := bases (firstRoute i).1

/-- The validity condition for the selected row route's first flag. -/
abbrev firstClassCheck (i : Fin 302) : Prop :=
  (sizedRun flagsSize actions (firstRoute i).2 i i).1.val = (firstBase i).val ∧ firstBase i ≤ i ∧
    ∀ g, firstBase (sizedImage flagsSize actions g i) = firstBase i

theorem firstClassPart0 : ∀ i : Fin (indexSliceWidth 302 (0 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (0 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart1 : ∀ i : Fin (indexSliceWidth 302 (1 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (1 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart2 : ∀ i : Fin (indexSliceWidth 302 (2 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (2 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart3 : ∀ i : Fin (indexSliceWidth 302 (3 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (3 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart4 : ∀ i : Fin (indexSliceWidth 302 (4 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (4 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart5 : ∀ i : Fin (indexSliceWidth 302 (5 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (5 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart6 : ∀ i : Fin (indexSliceWidth 302 (6 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (6 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart7 : ∀ i : Fin (indexSliceWidth 302 (7 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (7 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart8 : ∀ i : Fin (indexSliceWidth 302 (8 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (8 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart9 : ∀ i : Fin (indexSliceWidth 302 (9 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (9 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart10 : ∀ i : Fin (indexSliceWidth 302 (10 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (10 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart11 : ∀ i : Fin (indexSliceWidth 302 (11 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (11 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart12 : ∀ i : Fin (indexSliceWidth 302 (12 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (12 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart13 : ∀ i : Fin (indexSliceWidth 302 (13 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (13 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart14 : ∀ i : Fin (indexSliceWidth 302 (14 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (14 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart15 : ∀ i : Fin (indexSliceWidth 302 (15 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (15 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart16 : ∀ i : Fin (indexSliceWidth 302 (16 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (16 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart17 : ∀ i : Fin (indexSliceWidth 302 (17 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (17 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart18 : ∀ i : Fin (indexSliceWidth 302 (18 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (18 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel

theorem firstClassAll : ∀ i : Fin 302, firstClassCheck i := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact firstClassPart0
  · exact firstClassPart1
  · exact firstClassPart2
  · exact firstClassPart3
  · exact firstClassPart4
  · exact firstClassPart5
  · exact firstClassPart6
  · exact firstClassPart7
  · exact firstClassPart8
  · exact firstClassPart9
  · exact firstClassPart10
  · exact firstClassPart11
  · exact firstClassPart12
  · exact firstClassPart13
  · exact firstClassPart14
  · exact firstClassPart15
  · exact firstClassPart16
  · exact firstClassPart17
  · exact firstClassPart18

/-- The cell routes for the selected base flag positions. -/
def routeRows (i : Fin 182) : Array (Route 1) :=
  (if i.val < 91 then (if i.val < 45 then (if i.val < 22 then (if i.val < 11 then (if i.val < 5
    then (if i.val < 2 then (if i.val < 1 then RouteRow000 else RouteRow002) else (if i.val < 3
    then RouteRow003 else (if i.val < 4 then RouteRow004 else RouteRow006))) else (if i.val < 8
    then (if i.val < 6 then RouteRow007 else (if i.val < 7 then RouteRow010 else RouteRow011))
    else (if i.val < 9 then RouteRow012 else (if i.val < 10 then RouteRow013 else
    RouteRow014)))) else (if i.val < 16 then (if i.val < 13 then (if i.val < 12 then RouteRow015
    else RouteRow016) else (if i.val < 14 then RouteRow019 else (if i.val < 15 then RouteRow020
    else RouteRow021))) else (if i.val < 19 then (if i.val < 17 then RouteRow022 else (if i.val
    < 18 then RouteRow023 else RouteRow024)) else (if i.val < 20 then RouteRow025 else (if i.val
    < 21 then RouteRow026 else RouteRow027))))) else (if i.val < 33 then (if i.val < 27 then (if
    i.val < 24 then (if i.val < 23 then RouteRow028 else RouteRow029) else (if i.val < 25 then
    RouteRow030 else (if i.val < 26 then RouteRow031 else RouteRow032))) else (if i.val < 30
    then (if i.val < 28 then RouteRow033 else (if i.val < 29 then RouteRow034 else RouteRow035))
    else (if i.val < 31 then RouteRow036 else (if i.val < 32 then RouteRow037 else
    RouteRow038)))) else (if i.val < 39 then (if i.val < 36 then (if i.val < 34 then RouteRow039
    else (if i.val < 35 then RouteRow061 else RouteRow063)) else (if i.val < 37 then RouteRow064
    else (if i.val < 38 then RouteRow065 else RouteRow066))) else (if i.val < 42 then (if i.val
    < 40 then RouteRow069 else (if i.val < 41 then RouteRow071 else RouteRow072)) else (if i.val
    < 43 then RouteRow073 else (if i.val < 44 then RouteRow074 else RouteRow075)))))) else (if
    i.val < 68 then (if i.val < 56 then (if i.val < 50 then (if i.val < 47 then (if i.val < 46
    then RouteRow078 else RouteRow079) else (if i.val < 48 then RouteRow082 else (if i.val < 49
    then RouteRow083 else RouteRow084))) else (if i.val < 53 then (if i.val < 51 then
    RouteRow085 else (if i.val < 52 then RouteRow086 else RouteRow087)) else (if i.val < 54 then
    RouteRow090 else (if i.val < 55 then RouteRow091 else RouteRow093)))) else (if i.val < 62
    then (if i.val < 59 then (if i.val < 57 then RouteRow094 else (if i.val < 58 then
    RouteRow095 else RouteRow096)) else (if i.val < 60 then RouteRow098 else (if i.val < 61 then
    RouteRow099 else RouteRow100))) else (if i.val < 65 then (if i.val < 63 then RouteRow101
    else (if i.val < 64 then RouteRow102 else RouteRow103)) else (if i.val < 66 then RouteRow104
    else (if i.val < 67 then RouteRow105 else RouteRow106))))) else (if i.val < 79 then (if
    i.val < 73 then (if i.val < 70 then (if i.val < 69 then RouteRow107 else RouteRow108) else
    (if i.val < 71 then RouteRow109 else (if i.val < 72 then RouteRow110 else RouteRow111)))
    else (if i.val < 76 then (if i.val < 74 then RouteRow112 else (if i.val < 75 then
    RouteRow113 else RouteRow114)) else (if i.val < 77 then RouteRow115 else (if i.val < 78 then
    RouteRow133 else RouteRow135)))) else (if i.val < 85 then (if i.val < 82 then (if i.val < 80
    then RouteRow136 else (if i.val < 81 then RouteRow137 else RouteRow138)) else (if i.val < 83
    then RouteRow141 else (if i.val < 84 then RouteRow142 else RouteRow144))) else (if i.val <
    88 then (if i.val < 86 then RouteRow145 else (if i.val < 87 then RouteRow146 else
    RouteRow147)) else (if i.val < 89 then RouteRow148 else (if i.val < 90 then RouteRow151 else
    RouteRow152))))))) else (if i.val < 136 then (if i.val < 113 then (if i.val < 102 then (if
    i.val < 96 then (if i.val < 93 then (if i.val < 92 then RouteRow153 else RouteRow156) else
    (if i.val < 94 then RouteRow157 else (if i.val < 95 then RouteRow158 else RouteRow159)))
    else (if i.val < 99 then (if i.val < 97 then RouteRow160 else (if i.val < 98 then
    RouteRow161 else RouteRow164)) else (if i.val < 100 then RouteRow165 else (if i.val < 101
    then RouteRow167 else RouteRow168)))) else (if i.val < 107 then (if i.val < 104 then (if
    i.val < 103 then RouteRow169 else RouteRow170) else (if i.val < 105 then RouteRow172 else
    (if i.val < 106 then RouteRow173 else RouteRow174))) else (if i.val < 110 then (if i.val <
    108 then RouteRow175 else (if i.val < 109 then RouteRow176 else RouteRow177)) else (if i.val
    < 111 then RouteRow178 else (if i.val < 112 then RouteRow179 else RouteRow180))))) else (if
    i.val < 124 then (if i.val < 118 then (if i.val < 115 then (if i.val < 114 then RouteRow181
    else RouteRow182) else (if i.val < 116 then RouteRow183 else (if i.val < 117 then
    RouteRow184 else RouteRow185))) else (if i.val < 121 then (if i.val < 119 then RouteRow186
    else (if i.val < 120 then RouteRow187 else RouteRow188)) else (if i.val < 122 then
    RouteRow189 else (if i.val < 123 then RouteRow207 else RouteRow209)))) else (if i.val < 130
    then (if i.val < 127 then (if i.val < 125 then RouteRow210 else (if i.val < 126 then
    RouteRow211 else RouteRow212)) else (if i.val < 128 then RouteRow215 else (if i.val < 129
    then RouteRow216 else RouteRow218))) else (if i.val < 133 then (if i.val < 131 then
    RouteRow219 else (if i.val < 132 then RouteRow220 else RouteRow221)) else (if i.val < 134
    then RouteRow222 else (if i.val < 135 then RouteRow225 else RouteRow226)))))) else (if i.val
    < 159 then (if i.val < 147 then (if i.val < 141 then (if i.val < 138 then (if i.val < 137
    then RouteRow228 else RouteRow229) else (if i.val < 139 then RouteRow230 else (if i.val <
    140 then RouteRow232 else RouteRow233))) else (if i.val < 144 then (if i.val < 142 then
    RouteRow234 else (if i.val < 143 then RouteRow236 else RouteRow237)) else (if i.val < 145
    then RouteRow238 else (if i.val < 146 then RouteRow239 else RouteRow241)))) else (if i.val <
    153 then (if i.val < 150 then (if i.val < 148 then RouteRow242 else (if i.val < 149 then
    RouteRow243 else RouteRow244)) else (if i.val < 151 then RouteRow245 else (if i.val < 152
    then RouteRow246 else RouteRow247))) else (if i.val < 156 then (if i.val < 154 then
    RouteRow248 else (if i.val < 155 then RouteRow249 else RouteRow250)) else (if i.val < 157
    then RouteRow251 else (if i.val < 158 then RouteRow252 else RouteRow253))))) else (if i.val
    < 170 then (if i.val < 164 then (if i.val < 161 then (if i.val < 160 then RouteRow254 else
    RouteRow255) else (if i.val < 162 then RouteRow256 else (if i.val < 163 then RouteRow257
    else RouteRow258))) else (if i.val < 167 then (if i.val < 165 then RouteRow259 else (if
    i.val < 166 then RouteRow260 else RouteRow261)) else (if i.val < 168 then RouteRow281 else
    (if i.val < 169 then RouteRow283 else RouteRow284)))) else (if i.val < 176 then (if i.val <
    173 then (if i.val < 171 then RouteRow285 else (if i.val < 172 then RouteRow286 else
    RouteRow289)) else (if i.val < 174 then RouteRow290 else (if i.val < 175 then RouteRow291
    else RouteRow293))) else (if i.val < 179 then (if i.val < 177 then RouteRow294 else (if
    i.val < 178 then RouteRow295 else RouteRow296)) else (if i.val < 180 then RouteRow297 else
    (if i.val < 181 then RouteRow300 else RouteRow301))))))))

/-- Read the route to a representative from a base row and column. -/
def rowRoute (a : Fin 182) (j : Fin 302) : Route 1 :=
  ((routeRows a)[j.val - (bases a).val]?).getD default

private theorem rowAt (a : Fin 182) (j : Fin 302)
    (index : ℕ) (row : Array (Route 1)) (h : bases a ≤ j)
    (valid : index ≤ j.val →
      gluingEither (present := flagsPresent) (blockIndex index, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (row[j.val - index]?.getD default)).keys) (bound : index < 302)
    (hb : (bases a).cast flagsSize.symm = blockIndex index) (hr : routeRows a = row) :
    gluingEither (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  have baseValue : (bases a).val = (blockIndex index).val :=
    (Fin.val_cast flagsSize.symm (bases a)).symm.trans (congrArg Fin.val hb)
  rw [blockIndex_value index bound] at baseValue
  change (bases a).val ≤ j.val at h
  unfold rowRoute
  rw [hb, hr, baseValue]
  exact valid (baseValue ▸ h)

theorem rowKeys_eq (a : Fin 182) (j : Fin 302) (h : bases a ≤ j) :
    gluingEither (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  fin_cases a
  · exact rowAt _ _ 0 _ h (RouteRow000Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 2 _ h (RouteRow002Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 3 _ h (RouteRow003Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 4 _ h (RouteRow004Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 6 _ h (RouteRow006Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 7 _ h (RouteRow007Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 10 _ h (RouteRow010Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 11 _ h (RouteRow011Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 12 _ h (RouteRow012Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 13 _ h (RouteRow013Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 14 _ h (RouteRow014Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 15 _ h (RouteRow015Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 16 _ h (RouteRow016Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 19 _ h (RouteRow019Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 20 _ h (RouteRow020Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 21 _ h (RouteRow021Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 22 _ h (RouteRow022Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 23 _ h (RouteRow023Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 24 _ h (RouteRow024Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 25 _ h (RouteRow025Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 26 _ h (RouteRow026Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 27 _ h (RouteRow027Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 28 _ h (RouteRow028Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 29 _ h (RouteRow029Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 30 _ h (RouteRow030Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 31 _ h (RouteRow031Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 32 _ h (RouteRow032Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 33 _ h (RouteRow033Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 34 _ h (RouteRow034Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 35 _ h (RouteRow035Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 36 _ h (RouteRow036Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 37 _ h (RouteRow037Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 38 _ h (RouteRow038Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 39 _ h (RouteRow039Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 61 _ h (RouteRow061Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 63 _ h (RouteRow063Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 64 _ h (RouteRow064Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 65 _ h (RouteRow065Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 66 _ h (RouteRow066Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 69 _ h (RouteRow069Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 71 _ h (RouteRow071Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 72 _ h (RouteRow072Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 73 _ h (RouteRow073Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 74 _ h (RouteRow074Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 75 _ h (RouteRow075Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 78 _ h (RouteRow078Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 79 _ h (RouteRow079Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 82 _ h (RouteRow082Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 83 _ h (RouteRow083Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 84 _ h (RouteRow084Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 85 _ h (RouteRow085Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 86 _ h (RouteRow086Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 87 _ h (RouteRow087Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 90 _ h (RouteRow090Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 91 _ h (RouteRow091Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 93 _ h (RouteRow093Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 94 _ h (RouteRow094Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 95 _ h (RouteRow095Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 96 _ h (RouteRow096Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 98 _ h (RouteRow098Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 99 _ h (RouteRow099Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 100 _ h (RouteRow100Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 101 _ h (RouteRow101Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 102 _ h (RouteRow102Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 103 _ h (RouteRow103Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 104 _ h (RouteRow104Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 105 _ h (RouteRow105Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 106 _ h (RouteRow106Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 107 _ h (RouteRow107Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 108 _ h (RouteRow108Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 109 _ h (RouteRow109Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 110 _ h (RouteRow110Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 111 _ h (RouteRow111Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 112 _ h (RouteRow112Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 113 _ h (RouteRow113Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 114 _ h (RouteRow114Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 115 _ h (RouteRow115Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 133 _ h (RouteRow133Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 135 _ h (RouteRow135Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 136 _ h (RouteRow136Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 137 _ h (RouteRow137Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 138 _ h (RouteRow138Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 141 _ h (RouteRow141Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 142 _ h (RouteRow142Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 144 _ h (RouteRow144Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 145 _ h (RouteRow145Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 146 _ h (RouteRow146Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 147 _ h (RouteRow147Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 148 _ h (RouteRow148Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 151 _ h (RouteRow151Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 152 _ h (RouteRow152Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 153 _ h (RouteRow153Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 156 _ h (RouteRow156Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 157 _ h (RouteRow157Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 158 _ h (RouteRow158Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 159 _ h (RouteRow159Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 160 _ h (RouteRow160Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 161 _ h (RouteRow161Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 164 _ h (RouteRow164Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 165 _ h (RouteRow165Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 167 _ h (RouteRow167Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 168 _ h (RouteRow168Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 169 _ h (RouteRow169Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 170 _ h (RouteRow170Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 172 _ h (RouteRow172Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 173 _ h (RouteRow173Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 174 _ h (RouteRow174Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 175 _ h (RouteRow175Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 176 _ h (RouteRow176Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 177 _ h (RouteRow177Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 178 _ h (RouteRow178Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 179 _ h (RouteRow179Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 180 _ h (RouteRow180Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 181 _ h (RouteRow181Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 182 _ h (RouteRow182Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 183 _ h (RouteRow183Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 184 _ h (RouteRow184Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 185 _ h (RouteRow185Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 186 _ h (RouteRow186Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 187 _ h (RouteRow187Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 188 _ h (RouteRow188Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 189 _ h (RouteRow189Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 207 _ h (RouteRow207Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 209 _ h (RouteRow209Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 210 _ h (RouteRow210Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 211 _ h (RouteRow211Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 212 _ h (RouteRow212Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 215 _ h (RouteRow215Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 216 _ h (RouteRow216Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 218 _ h (RouteRow218Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 219 _ h (RouteRow219Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 220 _ h (RouteRow220Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 221 _ h (RouteRow221Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 222 _ h (RouteRow222Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 225 _ h (RouteRow225Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 226 _ h (RouteRow226Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 228 _ h (RouteRow228Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 229 _ h (RouteRow229Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 230 _ h (RouteRow230Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 232 _ h (RouteRow232Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 233 _ h (RouteRow233Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 234 _ h (RouteRow234Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 236 _ h (RouteRow236Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 237 _ h (RouteRow237Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 238 _ h (RouteRow238Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 239 _ h (RouteRow239Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 241 _ h (RouteRow241Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 242 _ h (RouteRow242Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 243 _ h (RouteRow243Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 244 _ h (RouteRow244Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 245 _ h (RouteRow245Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 246 _ h (RouteRow246Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 247 _ h (RouteRow247Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 248 _ h (RouteRow248Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 249 _ h (RouteRow249Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 250 _ h (RouteRow250Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 251 _ h (RouteRow251Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 252 _ h (RouteRow252Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 253 _ h (RouteRow253Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 254 _ h (RouteRow254Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 255 _ h (RouteRow255Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 256 _ h (RouteRow256Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 257 _ h (RouteRow257Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 258 _ h (RouteRow258Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 259 _ h (RouteRow259Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 260 _ h (RouteRow260Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 261 _ h (RouteRow261Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 281 _ h (RouteRow281Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 283 _ h (RouteRow283Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 284 _ h (RouteRow284Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 285 _ h (RouteRow285Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 286 _ h (RouteRow286Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 289 _ h (RouteRow289Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 290 _ h (RouteRow290Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 291 _ h (RouteRow291Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 293 _ h (RouteRow293Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 294 _ h (RouteRow294Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 295 _ h (RouteRow295Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 296 _ h (RouteRow296Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 297 _ h (RouteRow297Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 300 _ h (RouteRow300Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 301 _ h (RouteRow301Valid j) (by decide) (by checked_rfl) (by checked_rfl)

/-- Apply the first row route's actions to the specified column position. -/
def firstColumn (i j : Fin 302) : Fin 302 :=
  (sizedRun flagsSize actions (firstRoute i).2 j j).2


/-- Evaluate the same action on a column using its already verified packed images. -/
def fastColumn (i j : Fin 302) : Fin 302 :=
  ⟨(runPacked 302 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 302,
    Nat.mod_lt _ (by decide)⟩

theorem fastColumn_eq (i j : Fin 302) : fastColumn i j = firstColumn i j := by
  apply Fin.ext
  change (runPacked 302 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 302 =
    (sizedRun flagsSize actions (firstRoute i).2 j j).2.val
  exact runPacked_column_eq_sized flagsSize actions packedImages imageTable imageTable_eq
    packedImages_eq (firstRoute i).2 j j

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 302) : Route 1 :=
  if firstBase i ≤ firstBase j then rowRoute (firstRoute i).1 (fastColumn i j)
  else rowRoute (firstRoute j).1 (fastColumn j i)

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 302) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)).keys

theorem firstCell_keys (i j : Fin 302) (h : firstBase i ≤ firstBase j) :
    gluingEither (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (rowRoute (firstRoute i).1 (firstColumn i j))).keys := by
  have hs := sizedRun_preserves_class flagsSize actions firstBase
    (fun g i => (firstClassAll i).2.2 g)
    (firstRoute i).2 j
  have hleader : firstBase i ≤ firstBase (firstColumn i j) := hs ▸ h
  have heligible := hleader.trans (firstClassAll (firstColumn i j)).2.1
  exact gluingEither_of_sized_cell flagsSize actions (firstRoute i).2 i j _
    (Fin.ext (firstClassAll i).1) _
    (rowKeys_eq _ _ heligible)

theorem keys_eq (i j : Fin 302) (_h : i ≤ j) :
    gluingEither (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm)
      (keys i j) := by
  by_cases h : firstBase i ≤ firstBase j
  · simpa only [keys, routeAt, fastColumn_eq, ite_eq_left h] using firstCell_keys i j h
  · have hs := firstCell_keys j i (le_of_not_ge h)
    simpa only [keys, routeAt, fastColumn_eq, ite_eq_right h] using (gluingEither_swap _ _ _).mpr hs

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block339 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block339

open EN.Certificate.ReplayGluingRows.Block339 (flagsSize)



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block339.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block339.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block339.keys (i.cast flagsSize)
    (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block339.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) := by
  have checked := EN.Certificate.ReplayFlagActions.Block339.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- Read the checked rational entry at indices of the block's flag list. -/
noncomputable def matrixAtFlags (i j : Fin block.flags.size) : ℚ :=
  EN.Certificate.ReplaySquareRows.Block339.matrixQ (i.cast flagsSize) (j.cast flagsSize)

theorem matrixAtFlags_eq (i j : Fin block.flags.size) :
    matrixAtFlags i j = replaySquareCoefficient block i.val j.val :=
  VerifiedFlagAction.matrixAtFlags_eq_of_size flagsSize
    EN.Certificate.ReplaySquareRows.Block339.matrixQ
    (replaySquareCoefficient block) EN.Certificate.ReplaySquareRows.Block339.matrixQ_eq i j

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    matrixAtFlags (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_either H w D block root flags matrixAtFlags keys
    matrixAtFlags_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms matrixAtFlags
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice matrixAtFlags (reflectUpperKeys keys)
    start count h

theorem terms_numeric : terms =
    replayBlockTerms ReplaySquareRows.Block339.matrixQ
      (reflectUpperKeys ReplayFlagActions.Block339.keys) :=
  VerifiedFlagAction.replayBlockTerms_cast flagsSize
    ReplaySquareRows.Block339.matrixQ
    ReplayFlagActions.Block339.keys

theorem termSlice_numeric (start count : ℕ) (h : start + count ≤ 302) :
    termSlice start count (flagsSize.symm ▸ h) =
      replayBlockTermsSlice ReplaySquareRows.Block339.matrixQ (reflectUpperKeys
        ReplayFlagActions.Block339.keys) start count h :=
  VerifiedFlagAction.replayBlockTermsSlice_cast flagsSize
    ReplaySquareRows.Block339.matrixQ
    ReplayFlagActions.Block339.keys start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block339
end
end
