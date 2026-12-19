/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block347.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block347.Routes000
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitPairRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block347Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block347.PageCoordinates

/-! Check gluing witnesses and assemble the verified table for block 347. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block347.Rows -/
section

/- EN.Certificate.ReplayFlagActions.Block347.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block347



open EN.Certificate.ReplayGluingRows.Block347 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 376) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 376) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 0, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 376 := @Nat.sub_lt_sub_right j.val 376 0 h j.isLt
  let k : Fin 376 := ⟨j.val - 0, hj⟩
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
theorem RouteRow001Valid (j : Fin 376) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 1, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 375 := @Nat.sub_lt_sub_right j.val 376 1 h j.isLt
  let k : Fin 375 := ⟨j.val - 1, hj⟩
  have he : 1 + (j.val - 1) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow001OK k
  unfold RouteRow001Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow001[j.val - 1]?.getD default)
    (packedImage 1 RouteRow001Reversals (j.val - 1) == 1)
    (blockIndex 1, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 1 (by decide)] using hk)
theorem RouteRow003Valid (j : Fin 376) (h : 3 ≤ j.val) :
    let route := (RouteRow003[j.val - 3]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 3, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 3 < 373 := @Nat.sub_lt_sub_right j.val 376 3 h j.isLt
  let k : Fin 373 := ⟨j.val - 3, hj⟩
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
theorem RouteRow007Valid (j : Fin 376) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 7, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 369 := @Nat.sub_lt_sub_right j.val 376 7 h j.isLt
  let k : Fin 369 := ⟨j.val - 7, hj⟩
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
theorem RouteRow008Valid (j : Fin 376) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 8, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 368 := @Nat.sub_lt_sub_right j.val 376 8 h j.isLt
  let k : Fin 368 := ⟨j.val - 8, hj⟩
  have he : 8 + (j.val - 8) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow008OK k
  unfold RouteRow008Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow008[j.val - 8]?.getD default)
    (packedImage 1 RouteRow008Reversals (j.val - 8) == 1)
    (blockIndex 8, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 8 (by decide)] using hk)
theorem RouteRow009Valid (j : Fin 376) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 9, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 9 < 367 := @Nat.sub_lt_sub_right j.val 376 9 h j.isLt
  let k : Fin 367 := ⟨j.val - 9, hj⟩
  have he : 9 + (j.val - 9) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow009OK k
  unfold RouteRow009Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow009[j.val - 9]?.getD default)
    (packedImage 1 RouteRow009Reversals (j.val - 9) == 1)
    (blockIndex 9, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 9 (by decide)] using hk)
theorem RouteRow010Valid (j : Fin 376) (h : 10 ≤ j.val) :
    let route := (RouteRow010[j.val - 10]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 10, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 10 < 366 := @Nat.sub_lt_sub_right j.val 376 10 h j.isLt
  let k : Fin 366 := ⟨j.val - 10, hj⟩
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
theorem RouteRow011Valid (j : Fin 376) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 11, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 365 := @Nat.sub_lt_sub_right j.val 376 11 h j.isLt
  let k : Fin 365 := ⟨j.val - 11, hj⟩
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
theorem RouteRow014Valid (j : Fin 376) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 14, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 362 := @Nat.sub_lt_sub_right j.val 376 14 h j.isLt
  let k : Fin 362 := ⟨j.val - 14, hj⟩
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
theorem RouteRow015Valid (j : Fin 376) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 15, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 361 := @Nat.sub_lt_sub_right j.val 376 15 h j.isLt
  let k : Fin 361 := ⟨j.val - 15, hj⟩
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
theorem RouteRow016Valid (j : Fin 376) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 16, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 360 := @Nat.sub_lt_sub_right j.val 376 16 h j.isLt
  let k : Fin 360 := ⟨j.val - 16, hj⟩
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
theorem RouteRow017Valid (j : Fin 376) (h : 17 ≤ j.val) :
    let route := (RouteRow017[j.val - 17]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 17, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 17 < 359 := @Nat.sub_lt_sub_right j.val 376 17 h j.isLt
  let k : Fin 359 := ⟨j.val - 17, hj⟩
  have he : 17 + (j.val - 17) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow017OK k
  unfold RouteRow017Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow017[j.val - 17]?.getD default)
    (packedImage 1 RouteRow017Reversals (j.val - 17) == 1)
    (blockIndex 17, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 17 (by decide)] using hk)
theorem RouteRow018Valid (j : Fin 376) (h : 18 ≤ j.val) :
    let route := (RouteRow018[j.val - 18]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 18, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 18 < 358 := @Nat.sub_lt_sub_right j.val 376 18 h j.isLt
  let k : Fin 358 := ⟨j.val - 18, hj⟩
  have he : 18 + (j.val - 18) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow018OK k
  unfold RouteRow018Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow018[j.val - 18]?.getD default)
    (packedImage 1 RouteRow018Reversals (j.val - 18) == 1)
    (blockIndex 18, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 18 (by decide)] using hk)
theorem RouteRow021Valid (j : Fin 376) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 21, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 355 := @Nat.sub_lt_sub_right j.val 376 21 h j.isLt
  let k : Fin 355 := ⟨j.val - 21, hj⟩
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
theorem RouteRow022Valid (j : Fin 376) (h : 22 ≤ j.val) :
    let route := (RouteRow022[j.val - 22]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 22, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 22 < 354 := @Nat.sub_lt_sub_right j.val 376 22 h j.isLt
  let k : Fin 354 := ⟨j.val - 22, hj⟩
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
theorem RouteRow023Valid (j : Fin 376) (h : 23 ≤ j.val) :
    let route := (RouteRow023[j.val - 23]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 23, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 23 < 353 := @Nat.sub_lt_sub_right j.val 376 23 h j.isLt
  let k : Fin 353 := ⟨j.val - 23, hj⟩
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
theorem RouteRow024Valid (j : Fin 376) (h : 24 ≤ j.val) :
    let route := (RouteRow024[j.val - 24]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 24, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 24 < 352 := @Nat.sub_lt_sub_right j.val 376 24 h j.isLt
  let k : Fin 352 := ⟨j.val - 24, hj⟩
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
theorem RouteRow042Valid (j : Fin 376) (h : 42 ≤ j.val) :
    let route := (RouteRow042[j.val - 42]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 42, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 42 < 334 := @Nat.sub_lt_sub_right j.val 376 42 h j.isLt
  let k : Fin 334 := ⟨j.val - 42, hj⟩
  have he : 42 + (j.val - 42) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow042OK k
  unfold RouteRow042Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow042[j.val - 42]?.getD default)
    (packedImage 1 RouteRow042Reversals (j.val - 42) == 1)
    (blockIndex 42, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 42 (by decide)] using hk)
theorem RouteRow043Valid (j : Fin 376) (h : 43 ≤ j.val) :
    let route := (RouteRow043[j.val - 43]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 43, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 43 < 333 := @Nat.sub_lt_sub_right j.val 376 43 h j.isLt
  let k : Fin 333 := ⟨j.val - 43, hj⟩
  have he : 43 + (j.val - 43) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow043OK k
  unfold RouteRow043Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow043[j.val - 43]?.getD default)
    (packedImage 1 RouteRow043Reversals (j.val - 43) == 1)
    (blockIndex 43, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 43 (by decide)] using hk)
theorem RouteRow045Valid (j : Fin 376) (h : 45 ≤ j.val) :
    let route := (RouteRow045[j.val - 45]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 45, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 45 < 331 := @Nat.sub_lt_sub_right j.val 376 45 h j.isLt
  let k : Fin 331 := ⟨j.val - 45, hj⟩
  have he : 45 + (j.val - 45) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow045OK k
  unfold RouteRow045Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow045[j.val - 45]?.getD default)
    (packedImage 1 RouteRow045Reversals (j.val - 45) == 1)
    (blockIndex 45, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 45 (by decide)] using hk)
theorem RouteRow046Valid (j : Fin 376) (h : 46 ≤ j.val) :
    let route := (RouteRow046[j.val - 46]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 46, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 46 < 330 := @Nat.sub_lt_sub_right j.val 376 46 h j.isLt
  let k : Fin 330 := ⟨j.val - 46, hj⟩
  have he : 46 + (j.val - 46) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow046OK k
  unfold RouteRow046Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow046[j.val - 46]?.getD default)
    (packedImage 1 RouteRow046Reversals (j.val - 46) == 1)
    (blockIndex 46, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 46 (by decide)] using hk)
theorem RouteRow051Valid (j : Fin 376) (h : 51 ≤ j.val) :
    let route := (RouteRow051[j.val - 51]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 51, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 51 < 325 := @Nat.sub_lt_sub_right j.val 376 51 h j.isLt
  let k : Fin 325 := ⟨j.val - 51, hj⟩
  have he : 51 + (j.val - 51) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow051OK k
  unfold RouteRow051Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow051[j.val - 51]?.getD default)
    (packedImage 1 RouteRow051Reversals (j.val - 51) == 1)
    (blockIndex 51, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 51 (by decide)] using hk)
theorem RouteRow052Valid (j : Fin 376) (h : 52 ≤ j.val) :
    let route := (RouteRow052[j.val - 52]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 52, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 52 < 324 := @Nat.sub_lt_sub_right j.val 376 52 h j.isLt
  let k : Fin 324 := ⟨j.val - 52, hj⟩
  have he : 52 + (j.val - 52) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow052OK k
  unfold RouteRow052Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow052[j.val - 52]?.getD default)
    (packedImage 1 RouteRow052Reversals (j.val - 52) == 1)
    (blockIndex 52, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 52 (by decide)] using hk)
theorem RouteRow053Valid (j : Fin 376) (h : 53 ≤ j.val) :
    let route := (RouteRow053[j.val - 53]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 53, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 53 < 323 := @Nat.sub_lt_sub_right j.val 376 53 h j.isLt
  let k : Fin 323 := ⟨j.val - 53, hj⟩
  have he : 53 + (j.val - 53) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow053OK k
  unfold RouteRow053Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow053[j.val - 53]?.getD default)
    (packedImage 1 RouteRow053Reversals (j.val - 53) == 1)
    (blockIndex 53, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 53 (by decide)] using hk)
theorem RouteRow054Valid (j : Fin 376) (h : 54 ≤ j.val) :
    let route := (RouteRow054[j.val - 54]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 54, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 54 < 322 := @Nat.sub_lt_sub_right j.val 376 54 h j.isLt
  let k : Fin 322 := ⟨j.val - 54, hj⟩
  have he : 54 + (j.val - 54) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow054OK k
  unfold RouteRow054Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow054[j.val - 54]?.getD default)
    (packedImage 1 RouteRow054Reversals (j.val - 54) == 1)
    (blockIndex 54, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 54 (by decide)] using hk)
theorem RouteRow055Valid (j : Fin 376) (h : 55 ≤ j.val) :
    let route := (RouteRow055[j.val - 55]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 55, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 55 < 321 := @Nat.sub_lt_sub_right j.val 376 55 h j.isLt
  let k : Fin 321 := ⟨j.val - 55, hj⟩
  have he : 55 + (j.val - 55) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow055OK k
  unfold RouteRow055Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow055[j.val - 55]?.getD default)
    (packedImage 1 RouteRow055Reversals (j.val - 55) == 1)
    (blockIndex 55, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 55 (by decide)] using hk)
theorem RouteRow056Valid (j : Fin 376) (h : 56 ≤ j.val) :
    let route := (RouteRow056[j.val - 56]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 56, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 56 < 320 := @Nat.sub_lt_sub_right j.val 376 56 h j.isLt
  let k : Fin 320 := ⟨j.val - 56, hj⟩
  have he : 56 + (j.val - 56) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow056OK k
  unfold RouteRow056Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow056[j.val - 56]?.getD default)
    (packedImage 1 RouteRow056Reversals (j.val - 56) == 1)
    (blockIndex 56, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 56 (by decide)] using hk)
theorem RouteRow057Valid (j : Fin 376) (h : 57 ≤ j.val) :
    let route := (RouteRow057[j.val - 57]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 57, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 57 < 319 := @Nat.sub_lt_sub_right j.val 376 57 h j.isLt
  let k : Fin 319 := ⟨j.val - 57, hj⟩
  have he : 57 + (j.val - 57) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow057OK k
  unfold RouteRow057Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow057[j.val - 57]?.getD default)
    (packedImage 1 RouteRow057Reversals (j.val - 57) == 1)
    (blockIndex 57, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 57 (by decide)] using hk)
theorem RouteRow058Valid (j : Fin 376) (h : 58 ≤ j.val) :
    let route := (RouteRow058[j.val - 58]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 58, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 58 < 318 := @Nat.sub_lt_sub_right j.val 376 58 h j.isLt
  let k : Fin 318 := ⟨j.val - 58, hj⟩
  have he : 58 + (j.val - 58) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow058OK k
  unfold RouteRow058Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow058[j.val - 58]?.getD default)
    (packedImage 1 RouteRow058Reversals (j.val - 58) == 1)
    (blockIndex 58, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 58 (by decide)] using hk)
theorem RouteRow059Valid (j : Fin 376) (h : 59 ≤ j.val) :
    let route := (RouteRow059[j.val - 59]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 59, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 59 < 317 := @Nat.sub_lt_sub_right j.val 376 59 h j.isLt
  let k : Fin 317 := ⟨j.val - 59, hj⟩
  have he : 59 + (j.val - 59) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow059OK k
  unfold RouteRow059Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow059[j.val - 59]?.getD default)
    (packedImage 1 RouteRow059Reversals (j.val - 59) == 1)
    (blockIndex 59, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 59 (by decide)] using hk)
theorem RouteRow066Valid (j : Fin 376) (h : 66 ≤ j.val) :
    let route := (RouteRow066[j.val - 66]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 66, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 66 < 310 := @Nat.sub_lt_sub_right j.val 376 66 h j.isLt
  let k : Fin 310 := ⟨j.val - 66, hj⟩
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
theorem RouteRow067Valid (j : Fin 376) (h : 67 ≤ j.val) :
    let route := (RouteRow067[j.val - 67]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 67, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 67 < 309 := @Nat.sub_lt_sub_right j.val 376 67 h j.isLt
  let k : Fin 309 := ⟨j.val - 67, hj⟩
  have he : 67 + (j.val - 67) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow067OK k
  unfold RouteRow067Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow067[j.val - 67]?.getD default)
    (packedImage 1 RouteRow067Reversals (j.val - 67) == 1)
    (blockIndex 67, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 67 (by decide)] using hk)
theorem RouteRow068Valid (j : Fin 376) (h : 68 ≤ j.val) :
    let route := (RouteRow068[j.val - 68]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 68, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 68 < 308 := @Nat.sub_lt_sub_right j.val 376 68 h j.isLt
  let k : Fin 308 := ⟨j.val - 68, hj⟩
  have he : 68 + (j.val - 68) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow068OK k
  unfold RouteRow068Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow068[j.val - 68]?.getD default)
    (packedImage 1 RouteRow068Reversals (j.val - 68) == 1)
    (blockIndex 68, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 68 (by decide)] using hk)
theorem RouteRow069Valid (j : Fin 376) (h : 69 ≤ j.val) :
    let route := (RouteRow069[j.val - 69]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 69, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 69 < 307 := @Nat.sub_lt_sub_right j.val 376 69 h j.isLt
  let k : Fin 307 := ⟨j.val - 69, hj⟩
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
theorem RouteRow070Valid (j : Fin 376) (h : 70 ≤ j.val) :
    let route := (RouteRow070[j.val - 70]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 70, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 70 < 306 := @Nat.sub_lt_sub_right j.val 376 70 h j.isLt
  let k : Fin 306 := ⟨j.val - 70, hj⟩
  have he : 70 + (j.val - 70) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow070OK k
  unfold RouteRow070Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow070[j.val - 70]?.getD default)
    (packedImage 1 RouteRow070Reversals (j.val - 70) == 1)
    (blockIndex 70, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 70 (by decide)] using hk)
theorem RouteRow071Valid (j : Fin 376) (h : 71 ≤ j.val) :
    let route := (RouteRow071[j.val - 71]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 71, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 71 < 305 := @Nat.sub_lt_sub_right j.val 376 71 h j.isLt
  let k : Fin 305 := ⟨j.val - 71, hj⟩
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
theorem RouteRow072Valid (j : Fin 376) (h : 72 ≤ j.val) :
    let route := (RouteRow072[j.val - 72]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 72, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 72 < 304 := @Nat.sub_lt_sub_right j.val 376 72 h j.isLt
  let k : Fin 304 := ⟨j.val - 72, hj⟩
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
theorem RouteRow073Valid (j : Fin 376) (h : 73 ≤ j.val) :
    let route := (RouteRow073[j.val - 73]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 73, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 73 < 303 := @Nat.sub_lt_sub_right j.val 376 73 h j.isLt
  let k : Fin 303 := ⟨j.val - 73, hj⟩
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
theorem RouteRow074Valid (j : Fin 376) (h : 74 ≤ j.val) :
    let route := (RouteRow074[j.val - 74]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 74, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 74 < 302 := @Nat.sub_lt_sub_right j.val 376 74 h j.isLt
  let k : Fin 302 := ⟨j.val - 74, hj⟩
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
theorem RouteRow075Valid (j : Fin 376) (h : 75 ≤ j.val) :
    let route := (RouteRow075[j.val - 75]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 75, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 75 < 301 := @Nat.sub_lt_sub_right j.val 376 75 h j.isLt
  let k : Fin 301 := ⟨j.val - 75, hj⟩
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
theorem RouteRow076Valid (j : Fin 376) (h : 76 ≤ j.val) :
    let route := (RouteRow076[j.val - 76]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 76, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 76 < 300 := @Nat.sub_lt_sub_right j.val 376 76 h j.isLt
  let k : Fin 300 := ⟨j.val - 76, hj⟩
  have he : 76 + (j.val - 76) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow076OK k
  unfold RouteRow076Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow076[j.val - 76]?.getD default)
    (packedImage 1 RouteRow076Reversals (j.val - 76) == 1)
    (blockIndex 76, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 76 (by decide)] using hk)
theorem RouteRow077Valid (j : Fin 376) (h : 77 ≤ j.val) :
    let route := (RouteRow077[j.val - 77]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 77, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 77 < 299 := @Nat.sub_lt_sub_right j.val 376 77 h j.isLt
  let k : Fin 299 := ⟨j.val - 77, hj⟩
  have he : 77 + (j.val - 77) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow077OK k
  unfold RouteRow077Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow077[j.val - 77]?.getD default)
    (packedImage 1 RouteRow077Reversals (j.val - 77) == 1)
    (blockIndex 77, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 77 (by decide)] using hk)
theorem RouteRow078Valid (j : Fin 376) (h : 78 ≤ j.val) :
    let route := (RouteRow078[j.val - 78]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 78, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 78 < 298 := @Nat.sub_lt_sub_right j.val 376 78 h j.isLt
  let k : Fin 298 := ⟨j.val - 78, hj⟩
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
theorem RouteRow089Valid (j : Fin 376) (h : 89 ≤ j.val) :
    let route := (RouteRow089[j.val - 89]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 89, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 89 < 287 := @Nat.sub_lt_sub_right j.val 376 89 h j.isLt
  let k : Fin 287 := ⟨j.val - 89, hj⟩
  have he : 89 + (j.val - 89) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow089OK k
  unfold RouteRow089Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow089[j.val - 89]?.getD default)
    (packedImage 1 RouteRow089Reversals (j.val - 89) == 1)
    (blockIndex 89, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 89 (by decide)] using hk)
theorem RouteRow090Valid (j : Fin 376) (h : 90 ≤ j.val) :
    let route := (RouteRow090[j.val - 90]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 90, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 90 < 286 := @Nat.sub_lt_sub_right j.val 376 90 h j.isLt
  let k : Fin 286 := ⟨j.val - 90, hj⟩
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
theorem RouteRow091Valid (j : Fin 376) (h : 91 ≤ j.val) :
    let route := (RouteRow091[j.val - 91]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 91, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 91 < 285 := @Nat.sub_lt_sub_right j.val 376 91 h j.isLt
  let k : Fin 285 := ⟨j.val - 91, hj⟩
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
theorem RouteRow092Valid (j : Fin 376) (h : 92 ≤ j.val) :
    let route := (RouteRow092[j.val - 92]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 92, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 92 < 284 := @Nat.sub_lt_sub_right j.val 376 92 h j.isLt
  let k : Fin 284 := ⟨j.val - 92, hj⟩
  have he : 92 + (j.val - 92) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow092OK k
  unfold RouteRow092Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow092[j.val - 92]?.getD default)
    (packedImage 1 RouteRow092Reversals (j.val - 92) == 1)
    (blockIndex 92, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 92 (by decide)] using hk)
theorem RouteRow093Valid (j : Fin 376) (h : 93 ≤ j.val) :
    let route := (RouteRow093[j.val - 93]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 93, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 93 < 283 := @Nat.sub_lt_sub_right j.val 376 93 h j.isLt
  let k : Fin 283 := ⟨j.val - 93, hj⟩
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
theorem RouteRow098Valid (j : Fin 376) (h : 98 ≤ j.val) :
    let route := (RouteRow098[j.val - 98]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 98, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 98 < 278 := @Nat.sub_lt_sub_right j.val 376 98 h j.isLt
  let k : Fin 278 := ⟨j.val - 98, hj⟩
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
theorem RouteRow099Valid (j : Fin 376) (h : 99 ≤ j.val) :
    let route := (RouteRow099[j.val - 99]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 99, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 99 < 277 := @Nat.sub_lt_sub_right j.val 376 99 h j.isLt
  let k : Fin 277 := ⟨j.val - 99, hj⟩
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
theorem RouteRow148Valid (j : Fin 376) (h : 148 ≤ j.val) :
    let route := (RouteRow148[j.val - 148]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 148, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 148 < 228 := @Nat.sub_lt_sub_right j.val 376 148 h j.isLt
  let k : Fin 228 := ⟨j.val - 148, hj⟩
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
theorem RouteRow149Valid (j : Fin 376) (h : 149 ≤ j.val) :
    let route := (RouteRow149[j.val - 149]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 149, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 149 < 227 := @Nat.sub_lt_sub_right j.val 376 149 h j.isLt
  let k : Fin 227 := ⟨j.val - 149, hj⟩
  have he : 149 + (j.val - 149) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow149OK k
  unfold RouteRow149Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow149[j.val - 149]?.getD default)
    (packedImage 1 RouteRow149Reversals (j.val - 149) == 1)
    (blockIndex 149, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 149 (by decide)] using hk)
theorem RouteRow151Valid (j : Fin 376) (h : 151 ≤ j.val) :
    let route := (RouteRow151[j.val - 151]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 151, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 151 < 225 := @Nat.sub_lt_sub_right j.val 376 151 h j.isLt
  let k : Fin 225 := ⟨j.val - 151, hj⟩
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
theorem RouteRow155Valid (j : Fin 376) (h : 155 ≤ j.val) :
    let route := (RouteRow155[j.val - 155]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 155, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 155 < 221 := @Nat.sub_lt_sub_right j.val 376 155 h j.isLt
  let k : Fin 221 := ⟨j.val - 155, hj⟩
  have he : 155 + (j.val - 155) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow155OK k
  unfold RouteRow155Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow155[j.val - 155]?.getD default)
    (packedImage 1 RouteRow155Reversals (j.val - 155) == 1)
    (blockIndex 155, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 155 (by decide)] using hk)
theorem RouteRow156Valid (j : Fin 376) (h : 156 ≤ j.val) :
    let route := (RouteRow156[j.val - 156]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 156, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 156 < 220 := @Nat.sub_lt_sub_right j.val 376 156 h j.isLt
  let k : Fin 220 := ⟨j.val - 156, hj⟩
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
theorem RouteRow158Valid (j : Fin 376) (h : 158 ≤ j.val) :
    let route := (RouteRow158[j.val - 158]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 158, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 158 < 218 := @Nat.sub_lt_sub_right j.val 376 158 h j.isLt
  let k : Fin 218 := ⟨j.val - 158, hj⟩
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
theorem RouteRow159Valid (j : Fin 376) (h : 159 ≤ j.val) :
    let route := (RouteRow159[j.val - 159]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 159, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 159 < 217 := @Nat.sub_lt_sub_right j.val 376 159 h j.isLt
  let k : Fin 217 := ⟨j.val - 159, hj⟩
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
theorem RouteRow161Valid (j : Fin 376) (h : 161 ≤ j.val) :
    let route := (RouteRow161[j.val - 161]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 161, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 161 < 215 := @Nat.sub_lt_sub_right j.val 376 161 h j.isLt
  let k : Fin 215 := ⟨j.val - 161, hj⟩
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
theorem RouteRow162Valid (j : Fin 376) (h : 162 ≤ j.val) :
    let route := (RouteRow162[j.val - 162]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 162, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 162 < 214 := @Nat.sub_lt_sub_right j.val 376 162 h j.isLt
  let k : Fin 214 := ⟨j.val - 162, hj⟩
  have he : 162 + (j.val - 162) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow162OK k
  unfold RouteRow162Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow162[j.val - 162]?.getD default)
    (packedImage 1 RouteRow162Reversals (j.val - 162) == 1)
    (blockIndex 162, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 162 (by decide)] using hk)
theorem RouteRow163Valid (j : Fin 376) (h : 163 ≤ j.val) :
    let route := (RouteRow163[j.val - 163]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 163, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 163 < 213 := @Nat.sub_lt_sub_right j.val 376 163 h j.isLt
  let k : Fin 213 := ⟨j.val - 163, hj⟩
  have he : 163 + (j.val - 163) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow163OK k
  unfold RouteRow163Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow163[j.val - 163]?.getD default)
    (packedImage 1 RouteRow163Reversals (j.val - 163) == 1)
    (blockIndex 163, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 163 (by decide)] using hk)
theorem RouteRow165Valid (j : Fin 376) (h : 165 ≤ j.val) :
    let route := (RouteRow165[j.val - 165]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 165, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 165 < 211 := @Nat.sub_lt_sub_right j.val 376 165 h j.isLt
  let k : Fin 211 := ⟨j.val - 165, hj⟩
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
theorem RouteRow166Valid (j : Fin 376) (h : 166 ≤ j.val) :
    let route := (RouteRow166[j.val - 166]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 166, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 166 < 210 := @Nat.sub_lt_sub_right j.val 376 166 h j.isLt
  let k : Fin 210 := ⟨j.val - 166, hj⟩
  have he : 166 + (j.val - 166) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow166OK k
  unfold RouteRow166Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow166[j.val - 166]?.getD default)
    (packedImage 1 RouteRow166Reversals (j.val - 166) == 1)
    (blockIndex 166, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 166 (by decide)] using hk)
theorem RouteRow167Valid (j : Fin 376) (h : 167 ≤ j.val) :
    let route := (RouteRow167[j.val - 167]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 167, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 167 < 209 := @Nat.sub_lt_sub_right j.val 376 167 h j.isLt
  let k : Fin 209 := ⟨j.val - 167, hj⟩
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
theorem RouteRow180Valid (j : Fin 376) (h : 180 ≤ j.val) :
    let route := (RouteRow180[j.val - 180]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 180, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 180 < 196 := @Nat.sub_lt_sub_right j.val 376 180 h j.isLt
  let k : Fin 196 := ⟨j.val - 180, hj⟩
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
theorem RouteRow181Valid (j : Fin 376) (h : 181 ≤ j.val) :
    let route := (RouteRow181[j.val - 181]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 181, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 181 < 195 := @Nat.sub_lt_sub_right j.val 376 181 h j.isLt
  let k : Fin 195 := ⟨j.val - 181, hj⟩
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
theorem RouteRow183Valid (j : Fin 376) (h : 183 ≤ j.val) :
    let route := (RouteRow183[j.val - 183]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 183, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 183 < 193 := @Nat.sub_lt_sub_right j.val 376 183 h j.isLt
  let k : Fin 193 := ⟨j.val - 183, hj⟩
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
theorem RouteRow184Valid (j : Fin 376) (h : 184 ≤ j.val) :
    let route := (RouteRow184[j.val - 184]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 184, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 184 < 192 := @Nat.sub_lt_sub_right j.val 376 184 h j.isLt
  let k : Fin 192 := ⟨j.val - 184, hj⟩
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
theorem RouteRow189Valid (j : Fin 376) (h : 189 ≤ j.val) :
    let route := (RouteRow189[j.val - 189]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 189, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 189 < 187 := @Nat.sub_lt_sub_right j.val 376 189 h j.isLt
  let k : Fin 187 := ⟨j.val - 189, hj⟩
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
theorem RouteRow190Valid (j : Fin 376) (h : 190 ≤ j.val) :
    let route := (RouteRow190[j.val - 190]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 190, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 190 < 186 := @Nat.sub_lt_sub_right j.val 376 190 h j.isLt
  let k : Fin 186 := ⟨j.val - 190, hj⟩
  have he : 190 + (j.val - 190) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow190OK k
  unfold RouteRow190Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow190[j.val - 190]?.getD default)
    (packedImage 1 RouteRow190Reversals (j.val - 190) == 1)
    (blockIndex 190, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 190 (by decide)] using hk)
theorem RouteRow192Valid (j : Fin 376) (h : 192 ≤ j.val) :
    let route := (RouteRow192[j.val - 192]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 192, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 192 < 184 := @Nat.sub_lt_sub_right j.val 376 192 h j.isLt
  let k : Fin 184 := ⟨j.val - 192, hj⟩
  have he : 192 + (j.val - 192) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow192OK k
  unfold RouteRow192Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow192[j.val - 192]?.getD default)
    (packedImage 1 RouteRow192Reversals (j.val - 192) == 1)
    (blockIndex 192, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 192 (by decide)] using hk)
theorem RouteRow193Valid (j : Fin 376) (h : 193 ≤ j.val) :
    let route := (RouteRow193[j.val - 193]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 193, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 193 < 183 := @Nat.sub_lt_sub_right j.val 376 193 h j.isLt
  let k : Fin 183 := ⟨j.val - 193, hj⟩
  have he : 193 + (j.val - 193) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow193OK k
  unfold RouteRow193Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow193[j.val - 193]?.getD default)
    (packedImage 1 RouteRow193Reversals (j.val - 193) == 1)
    (blockIndex 193, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 193 (by decide)] using hk)
theorem RouteRow194Valid (j : Fin 376) (h : 194 ≤ j.val) :
    let route := (RouteRow194[j.val - 194]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 194, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 194 < 182 := @Nat.sub_lt_sub_right j.val 376 194 h j.isLt
  let k : Fin 182 := ⟨j.val - 194, hj⟩
  have he : 194 + (j.val - 194) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow194OK k
  unfold RouteRow194Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow194[j.val - 194]?.getD default)
    (packedImage 1 RouteRow194Reversals (j.val - 194) == 1)
    (blockIndex 194, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 194 (by decide)] using hk)
theorem RouteRow195Valid (j : Fin 376) (h : 195 ≤ j.val) :
    let route := (RouteRow195[j.val - 195]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 195, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 195 < 181 := @Nat.sub_lt_sub_right j.val 376 195 h j.isLt
  let k : Fin 181 := ⟨j.val - 195, hj⟩
  have he : 195 + (j.val - 195) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow195OK k
  unfold RouteRow195Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow195[j.val - 195]?.getD default)
    (packedImage 1 RouteRow195Reversals (j.val - 195) == 1)
    (blockIndex 195, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 195 (by decide)] using hk)
theorem RouteRow198Valid (j : Fin 376) (h : 198 ≤ j.val) :
    let route := (RouteRow198[j.val - 198]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 198, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 198 < 178 := @Nat.sub_lt_sub_right j.val 376 198 h j.isLt
  let k : Fin 178 := ⟨j.val - 198, hj⟩
  have he : 198 + (j.val - 198) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow198OK k
  unfold RouteRow198Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow198[j.val - 198]?.getD default)
    (packedImage 1 RouteRow198Reversals (j.val - 198) == 1)
    (blockIndex 198, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 198 (by decide)] using hk)
theorem RouteRow199Valid (j : Fin 376) (h : 199 ≤ j.val) :
    let route := (RouteRow199[j.val - 199]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 199, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 199 < 177 := @Nat.sub_lt_sub_right j.val 376 199 h j.isLt
  let k : Fin 177 := ⟨j.val - 199, hj⟩
  have he : 199 + (j.val - 199) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow199OK k
  unfold RouteRow199Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow199[j.val - 199]?.getD default)
    (packedImage 1 RouteRow199Reversals (j.val - 199) == 1)
    (blockIndex 199, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 199 (by decide)] using hk)
theorem RouteRow206Valid (j : Fin 376) (h : 206 ≤ j.val) :
    let route := (RouteRow206[j.val - 206]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 206, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 206 < 170 := @Nat.sub_lt_sub_right j.val 376 206 h j.isLt
  let k : Fin 170 := ⟨j.val - 206, hj⟩
  have he : 206 + (j.val - 206) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow206OK k
  unfold RouteRow206Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow206[j.val - 206]?.getD default)
    (packedImage 1 RouteRow206Reversals (j.val - 206) == 1)
    (blockIndex 206, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 206 (by decide)] using hk)
theorem RouteRow207Valid (j : Fin 376) (h : 207 ≤ j.val) :
    let route := (RouteRow207[j.val - 207]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 207, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 207 < 169 := @Nat.sub_lt_sub_right j.val 376 207 h j.isLt
  let k : Fin 169 := ⟨j.val - 207, hj⟩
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
theorem RouteRow208Valid (j : Fin 376) (h : 208 ≤ j.val) :
    let route := (RouteRow208[j.val - 208]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 208, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 208 < 168 := @Nat.sub_lt_sub_right j.val 376 208 h j.isLt
  let k : Fin 168 := ⟨j.val - 208, hj⟩
  have he : 208 + (j.val - 208) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow208OK k
  unfold RouteRow208Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow208[j.val - 208]?.getD default)
    (packedImage 1 RouteRow208Reversals (j.val - 208) == 1)
    (blockIndex 208, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 208 (by decide)] using hk)
theorem RouteRow209Valid (j : Fin 376) (h : 209 ≤ j.val) :
    let route := (RouteRow209[j.val - 209]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 209, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 209 < 167 := @Nat.sub_lt_sub_right j.val 376 209 h j.isLt
  let k : Fin 167 := ⟨j.val - 209, hj⟩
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
theorem RouteRow210Valid (j : Fin 376) (h : 210 ≤ j.val) :
    let route := (RouteRow210[j.val - 210]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 210, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 210 < 166 := @Nat.sub_lt_sub_right j.val 376 210 h j.isLt
  let k : Fin 166 := ⟨j.val - 210, hj⟩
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
theorem RouteRow212Valid (j : Fin 376) (h : 212 ≤ j.val) :
    let route := (RouteRow212[j.val - 212]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 212, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 212 < 164 := @Nat.sub_lt_sub_right j.val 376 212 h j.isLt
  let k : Fin 164 := ⟨j.val - 212, hj⟩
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
theorem RouteRow213Valid (j : Fin 376) (h : 213 ≤ j.val) :
    let route := (RouteRow213[j.val - 213]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 213, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 213 < 163 := @Nat.sub_lt_sub_right j.val 376 213 h j.isLt
  let k : Fin 163 := ⟨j.val - 213, hj⟩
  have he : 213 + (j.val - 213) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow213OK k
  unfold RouteRow213Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow213[j.val - 213]?.getD default)
    (packedImage 1 RouteRow213Reversals (j.val - 213) == 1)
    (blockIndex 213, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 213 (by decide)] using hk)
theorem RouteRow214Valid (j : Fin 376) (h : 214 ≤ j.val) :
    let route := (RouteRow214[j.val - 214]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 214, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 214 < 162 := @Nat.sub_lt_sub_right j.val 376 214 h j.isLt
  let k : Fin 162 := ⟨j.val - 214, hj⟩
  have he : 214 + (j.val - 214) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow214OK k
  unfold RouteRow214Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow214[j.val - 214]?.getD default)
    (packedImage 1 RouteRow214Reversals (j.val - 214) == 1)
    (blockIndex 214, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 214 (by decide)] using hk)
theorem RouteRow216Valid (j : Fin 376) (h : 216 ≤ j.val) :
    let route := (RouteRow216[j.val - 216]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 216, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 216 < 160 := @Nat.sub_lt_sub_right j.val 376 216 h j.isLt
  let k : Fin 160 := ⟨j.val - 216, hj⟩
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
theorem RouteRow217Valid (j : Fin 376) (h : 217 ≤ j.val) :
    let route := (RouteRow217[j.val - 217]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 217, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 217 < 159 := @Nat.sub_lt_sub_right j.val 376 217 h j.isLt
  let k : Fin 159 := ⟨j.val - 217, hj⟩
  have he : 217 + (j.val - 217) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow217OK k
  unfold RouteRow217Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow217[j.val - 217]?.getD default)
    (packedImage 1 RouteRow217Reversals (j.val - 217) == 1)
    (blockIndex 217, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 217 (by decide)] using hk)
theorem RouteRow218Valid (j : Fin 376) (h : 218 ≤ j.val) :
    let route := (RouteRow218[j.val - 218]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 218, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 218 < 158 := @Nat.sub_lt_sub_right j.val 376 218 h j.isLt
  let k : Fin 158 := ⟨j.val - 218, hj⟩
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
theorem RouteRow229Valid (j : Fin 376) (h : 229 ≤ j.val) :
    let route := (RouteRow229[j.val - 229]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 229, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 229 < 147 := @Nat.sub_lt_sub_right j.val 376 229 h j.isLt
  let k : Fin 147 := ⟨j.val - 229, hj⟩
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
theorem RouteRow230Valid (j : Fin 376) (h : 230 ≤ j.val) :
    let route := (RouteRow230[j.val - 230]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 230, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 230 < 146 := @Nat.sub_lt_sub_right j.val 376 230 h j.isLt
  let k : Fin 146 := ⟨j.val - 230, hj⟩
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
theorem RouteRow232Valid (j : Fin 376) (h : 232 ≤ j.val) :
    let route := (RouteRow232[j.val - 232]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 232, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 232 < 144 := @Nat.sub_lt_sub_right j.val 376 232 h j.isLt
  let k : Fin 144 := ⟨j.val - 232, hj⟩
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
theorem RouteRow233Valid (j : Fin 376) (h : 233 ≤ j.val) :
    let route := (RouteRow233[j.val - 233]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 233, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 233 < 143 := @Nat.sub_lt_sub_right j.val 376 233 h j.isLt
  let k : Fin 143 := ⟨j.val - 233, hj⟩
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
theorem RouteRow238Valid (j : Fin 376) (h : 238 ≤ j.val) :
    let route := (RouteRow238[j.val - 238]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 238, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 238 < 138 := @Nat.sub_lt_sub_right j.val 376 238 h j.isLt
  let k : Fin 138 := ⟨j.val - 238, hj⟩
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
theorem RouteRow239Valid (j : Fin 376) (h : 239 ≤ j.val) :
    let route := (RouteRow239[j.val - 239]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 239, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 239 < 137 := @Nat.sub_lt_sub_right j.val 376 239 h j.isLt
  let k : Fin 137 := ⟨j.val - 239, hj⟩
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
theorem RouteRow240Valid (j : Fin 376) (h : 240 ≤ j.val) :
    let route := (RouteRow240[j.val - 240]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 240, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 240 < 136 := @Nat.sub_lt_sub_right j.val 376 240 h j.isLt
  let k : Fin 136 := ⟨j.val - 240, hj⟩
  have he : 240 + (j.val - 240) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow240OK k
  unfold RouteRow240Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow240[j.val - 240]?.getD default)
    (packedImage 1 RouteRow240Reversals (j.val - 240) == 1)
    (blockIndex 240, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 240 (by decide)] using hk)
theorem RouteRow241Valid (j : Fin 376) (h : 241 ≤ j.val) :
    let route := (RouteRow241[j.val - 241]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 241, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 241 < 135 := @Nat.sub_lt_sub_right j.val 376 241 h j.isLt
  let k : Fin 135 := ⟨j.val - 241, hj⟩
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
theorem RouteRow242Valid (j : Fin 376) (h : 242 ≤ j.val) :
    let route := (RouteRow242[j.val - 242]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 242, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 242 < 134 := @Nat.sub_lt_sub_right j.val 376 242 h j.isLt
  let k : Fin 134 := ⟨j.val - 242, hj⟩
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
theorem RouteRow243Valid (j : Fin 376) (h : 243 ≤ j.val) :
    let route := (RouteRow243[j.val - 243]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 243, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 243 < 133 := @Nat.sub_lt_sub_right j.val 376 243 h j.isLt
  let k : Fin 133 := ⟨j.val - 243, hj⟩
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
theorem RouteRow247Valid (j : Fin 376) (h : 247 ≤ j.val) :
    let route := (RouteRow247[j.val - 247]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 247, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 247 < 129 := @Nat.sub_lt_sub_right j.val 376 247 h j.isLt
  let k : Fin 129 := ⟨j.val - 247, hj⟩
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
theorem RouteRow248Valid (j : Fin 376) (h : 248 ≤ j.val) :
    let route := (RouteRow248[j.val - 248]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 248, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 248 < 128 := @Nat.sub_lt_sub_right j.val 376 248 h j.isLt
  let k : Fin 128 := ⟨j.val - 248, hj⟩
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
theorem RouteRow249Valid (j : Fin 376) (h : 249 ≤ j.val) :
    let route := (RouteRow249[j.val - 249]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 249, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 249 < 127 := @Nat.sub_lt_sub_right j.val 376 249 h j.isLt
  let k : Fin 127 := ⟨j.val - 249, hj⟩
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
theorem RouteRow250Valid (j : Fin 376) (h : 250 ≤ j.val) :
    let route := (RouteRow250[j.val - 250]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 250, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 250 < 126 := @Nat.sub_lt_sub_right j.val 376 250 h j.isLt
  let k : Fin 126 := ⟨j.val - 250, hj⟩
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
theorem RouteRow251Valid (j : Fin 376) (h : 251 ≤ j.val) :
    let route := (RouteRow251[j.val - 251]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 251, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 251 < 125 := @Nat.sub_lt_sub_right j.val 376 251 h j.isLt
  let k : Fin 125 := ⟨j.val - 251, hj⟩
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
theorem RouteRow252Valid (j : Fin 376) (h : 252 ≤ j.val) :
    let route := (RouteRow252[j.val - 252]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 252, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 252 < 124 := @Nat.sub_lt_sub_right j.val 376 252 h j.isLt
  let k : Fin 124 := ⟨j.val - 252, hj⟩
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
theorem RouteRow253Valid (j : Fin 376) (h : 253 ≤ j.val) :
    let route := (RouteRow253[j.val - 253]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 253, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 253 < 123 := @Nat.sub_lt_sub_right j.val 376 253 h j.isLt
  let k : Fin 123 := ⟨j.val - 253, hj⟩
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
theorem RouteRow254Valid (j : Fin 376) (h : 254 ≤ j.val) :
    let route := (RouteRow254[j.val - 254]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 254, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 254 < 122 := @Nat.sub_lt_sub_right j.val 376 254 h j.isLt
  let k : Fin 122 := ⟨j.val - 254, hj⟩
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
theorem RouteRow255Valid (j : Fin 376) (h : 255 ≤ j.val) :
    let route := (RouteRow255[j.val - 255]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 255, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 255 < 121 := @Nat.sub_lt_sub_right j.val 376 255 h j.isLt
  let k : Fin 121 := ⟨j.val - 255, hj⟩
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
theorem RouteRow256Valid (j : Fin 376) (h : 256 ≤ j.val) :
    let route := (RouteRow256[j.val - 256]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 256, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 256 < 120 := @Nat.sub_lt_sub_right j.val 376 256 h j.isLt
  let k : Fin 120 := ⟨j.val - 256, hj⟩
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
theorem RouteRow257Valid (j : Fin 376) (h : 257 ≤ j.val) :
    let route := (RouteRow257[j.val - 257]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 257, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 257 < 119 := @Nat.sub_lt_sub_right j.val 376 257 h j.isLt
  let k : Fin 119 := ⟨j.val - 257, hj⟩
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
theorem RouteRow258Valid (j : Fin 376) (h : 258 ≤ j.val) :
    let route := (RouteRow258[j.val - 258]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 258, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 258 < 118 := @Nat.sub_lt_sub_right j.val 376 258 h j.isLt
  let k : Fin 118 := ⟨j.val - 258, hj⟩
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
theorem RouteRow259Valid (j : Fin 376) (h : 259 ≤ j.val) :
    let route := (RouteRow259[j.val - 259]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 259, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 259 < 117 := @Nat.sub_lt_sub_right j.val 376 259 h j.isLt
  let k : Fin 117 := ⟨j.val - 259, hj⟩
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
theorem RouteRow260Valid (j : Fin 376) (h : 260 ≤ j.val) :
    let route := (RouteRow260[j.val - 260]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 260, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 260 < 116 := @Nat.sub_lt_sub_right j.val 376 260 h j.isLt
  let k : Fin 116 := ⟨j.val - 260, hj⟩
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
theorem RouteRow272Valid (j : Fin 376) (h : 272 ≤ j.val) :
    let route := (RouteRow272[j.val - 272]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 272, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 272 < 104 := @Nat.sub_lt_sub_right j.val 376 272 h j.isLt
  let k : Fin 104 := ⟨j.val - 272, hj⟩
  have he : 272 + (j.val - 272) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow272OK k
  unfold RouteRow272Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow272[j.val - 272]?.getD default)
    (packedImage 1 RouteRow272Reversals (j.val - 272) == 1)
    (blockIndex 272, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 272 (by decide)] using hk)
theorem RouteRow273Valid (j : Fin 376) (h : 273 ≤ j.val) :
    let route := (RouteRow273[j.val - 273]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 273, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 273 < 103 := @Nat.sub_lt_sub_right j.val 376 273 h j.isLt
  let k : Fin 103 := ⟨j.val - 273, hj⟩
  have he : 273 + (j.val - 273) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow273OK k
  unfold RouteRow273Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow273[j.val - 273]?.getD default)
    (packedImage 1 RouteRow273Reversals (j.val - 273) == 1)
    (blockIndex 273, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 273 (by decide)] using hk)
theorem RouteRow274Valid (j : Fin 376) (h : 274 ≤ j.val) :
    let route := (RouteRow274[j.val - 274]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 274, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 274 < 102 := @Nat.sub_lt_sub_right j.val 376 274 h j.isLt
  let k : Fin 102 := ⟨j.val - 274, hj⟩
  have he : 274 + (j.val - 274) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow274OK k
  unfold RouteRow274Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow274[j.val - 274]?.getD default)
    (packedImage 1 RouteRow274Reversals (j.val - 274) == 1)
    (blockIndex 274, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 274 (by decide)] using hk)
theorem RouteRow275Valid (j : Fin 376) (h : 275 ≤ j.val) :
    let route := (RouteRow275[j.val - 275]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 275, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 275 < 101 := @Nat.sub_lt_sub_right j.val 376 275 h j.isLt
  let k : Fin 101 := ⟨j.val - 275, hj⟩
  have he : 275 + (j.val - 275) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow275OK k
  unfold RouteRow275Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow275[j.val - 275]?.getD default)
    (packedImage 1 RouteRow275Reversals (j.val - 275) == 1)
    (blockIndex 275, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 275 (by decide)] using hk)
theorem RouteRow276Valid (j : Fin 376) (h : 276 ≤ j.val) :
    let route := (RouteRow276[j.val - 276]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 276, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 276 < 100 := @Nat.sub_lt_sub_right j.val 376 276 h j.isLt
  let k : Fin 100 := ⟨j.val - 276, hj⟩
  have he : 276 + (j.val - 276) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow276OK k
  unfold RouteRow276Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow276[j.val - 276]?.getD default)
    (packedImage 1 RouteRow276Reversals (j.val - 276) == 1)
    (blockIndex 276, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 276 (by decide)] using hk)
theorem RouteRow281Valid (j : Fin 376) (h : 281 ≤ j.val) :
    let route := (RouteRow281[j.val - 281]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 281, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 281 < 95 := @Nat.sub_lt_sub_right j.val 376 281 h j.isLt
  let k : Fin 95 := ⟨j.val - 281, hj⟩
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
theorem RouteRow282Valid (j : Fin 376) (h : 282 ≤ j.val) :
    let route := (RouteRow282[j.val - 282]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 282, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 282 < 94 := @Nat.sub_lt_sub_right j.val 376 282 h j.isLt
  let k : Fin 94 := ⟨j.val - 282, hj⟩
  have he : 282 + (j.val - 282) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow282OK k
  unfold RouteRow282Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow282[j.val - 282]?.getD default)
    (packedImage 1 RouteRow282Reversals (j.val - 282) == 1)
    (blockIndex 282, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 282 (by decide)] using hk)
theorem RouteRow283Valid (j : Fin 376) (h : 283 ≤ j.val) :
    let route := (RouteRow283[j.val - 283]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 283, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 283 < 93 := @Nat.sub_lt_sub_right j.val 376 283 h j.isLt
  let k : Fin 93 := ⟨j.val - 283, hj⟩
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
theorem RouteRow328Valid (j : Fin 376) (h : 328 ≤ j.val) :
    let route := (RouteRow328[j.val - 328]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 328, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 328 < 48 := @Nat.sub_lt_sub_right j.val 376 328 h j.isLt
  let k : Fin 48 := ⟨j.val - 328, hj⟩
  have he : 328 + (j.val - 328) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow328OK k
  unfold RouteRow328Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow328[j.val - 328]?.getD default)
    (packedImage 1 RouteRow328Reversals (j.val - 328) == 1)
    (blockIndex 328, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 328 (by decide)] using hk)
theorem RouteRow329Valid (j : Fin 376) (h : 329 ≤ j.val) :
    let route := (RouteRow329[j.val - 329]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 329, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 329 < 47 := @Nat.sub_lt_sub_right j.val 376 329 h j.isLt
  let k : Fin 47 := ⟨j.val - 329, hj⟩
  have he : 329 + (j.val - 329) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow329OK k
  unfold RouteRow329Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow329[j.val - 329]?.getD default)
    (packedImage 1 RouteRow329Reversals (j.val - 329) == 1)
    (blockIndex 329, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 329 (by decide)] using hk)
theorem RouteRow331Valid (j : Fin 376) (h : 331 ≤ j.val) :
    let route := (RouteRow331[j.val - 331]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 331, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 331 < 45 := @Nat.sub_lt_sub_right j.val 376 331 h j.isLt
  let k : Fin 45 := ⟨j.val - 331, hj⟩
  have he : 331 + (j.val - 331) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow331OK k
  unfold RouteRow331Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow331[j.val - 331]?.getD default)
    (packedImage 1 RouteRow331Reversals (j.val - 331) == 1)
    (blockIndex 331, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 331 (by decide)] using hk)
theorem RouteRow335Valid (j : Fin 376) (h : 335 ≤ j.val) :
    let route := (RouteRow335[j.val - 335]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 335, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 335 < 41 := @Nat.sub_lt_sub_right j.val 376 335 h j.isLt
  let k : Fin 41 := ⟨j.val - 335, hj⟩
  have he : 335 + (j.val - 335) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow335OK k
  unfold RouteRow335Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow335[j.val - 335]?.getD default)
    (packedImage 1 RouteRow335Reversals (j.val - 335) == 1)
    (blockIndex 335, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 335 (by decide)] using hk)
theorem RouteRow336Valid (j : Fin 376) (h : 336 ≤ j.val) :
    let route := (RouteRow336[j.val - 336]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 336, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 336 < 40 := @Nat.sub_lt_sub_right j.val 376 336 h j.isLt
  let k : Fin 40 := ⟨j.val - 336, hj⟩
  have he : 336 + (j.val - 336) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow336OK k
  unfold RouteRow336Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow336[j.val - 336]?.getD default)
    (packedImage 1 RouteRow336Reversals (j.val - 336) == 1)
    (blockIndex 336, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 336 (by decide)] using hk)
theorem RouteRow338Valid (j : Fin 376) (h : 338 ≤ j.val) :
    let route := (RouteRow338[j.val - 338]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 338, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 338 < 38 := @Nat.sub_lt_sub_right j.val 376 338 h j.isLt
  let k : Fin 38 := ⟨j.val - 338, hj⟩
  have he : 338 + (j.val - 338) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow338OK k
  unfold RouteRow338Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow338[j.val - 338]?.getD default)
    (packedImage 1 RouteRow338Reversals (j.val - 338) == 1)
    (blockIndex 338, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 338 (by decide)] using hk)
theorem RouteRow339Valid (j : Fin 376) (h : 339 ≤ j.val) :
    let route := (RouteRow339[j.val - 339]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 339, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 339 < 37 := @Nat.sub_lt_sub_right j.val 376 339 h j.isLt
  let k : Fin 37 := ⟨j.val - 339, hj⟩
  have he : 339 + (j.val - 339) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow339OK k
  unfold RouteRow339Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow339[j.val - 339]?.getD default)
    (packedImage 1 RouteRow339Reversals (j.val - 339) == 1)
    (blockIndex 339, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 339 (by decide)] using hk)
theorem RouteRow340Valid (j : Fin 376) (h : 340 ≤ j.val) :
    let route := (RouteRow340[j.val - 340]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 340, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 340 < 36 := @Nat.sub_lt_sub_right j.val 376 340 h j.isLt
  let k : Fin 36 := ⟨j.val - 340, hj⟩
  have he : 340 + (j.val - 340) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow340OK k
  unfold RouteRow340Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow340[j.val - 340]?.getD default)
    (packedImage 1 RouteRow340Reversals (j.val - 340) == 1)
    (blockIndex 340, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 340 (by decide)] using hk)
theorem RouteRow342Valid (j : Fin 376) (h : 342 ≤ j.val) :
    let route := (RouteRow342[j.val - 342]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 342, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 342 < 34 := @Nat.sub_lt_sub_right j.val 376 342 h j.isLt
  let k : Fin 34 := ⟨j.val - 342, hj⟩
  have he : 342 + (j.val - 342) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow342OK k
  unfold RouteRow342Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow342[j.val - 342]?.getD default)
    (packedImage 1 RouteRow342Reversals (j.val - 342) == 1)
    (blockIndex 342, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 342 (by decide)] using hk)
theorem RouteRow343Valid (j : Fin 376) (h : 343 ≤ j.val) :
    let route := (RouteRow343[j.val - 343]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 343, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 343 < 33 := @Nat.sub_lt_sub_right j.val 376 343 h j.isLt
  let k : Fin 33 := ⟨j.val - 343, hj⟩
  have he : 343 + (j.val - 343) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow343OK k
  unfold RouteRow343Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow343[j.val - 343]?.getD default)
    (packedImage 1 RouteRow343Reversals (j.val - 343) == 1)
    (blockIndex 343, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 343 (by decide)] using hk)
theorem RouteRow344Valid (j : Fin 376) (h : 344 ≤ j.val) :
    let route := (RouteRow344[j.val - 344]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 344, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 344 < 32 := @Nat.sub_lt_sub_right j.val 376 344 h j.isLt
  let k : Fin 32 := ⟨j.val - 344, hj⟩
  have he : 344 + (j.val - 344) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow344OK k
  unfold RouteRow344Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow344[j.val - 344]?.getD default)
    (packedImage 1 RouteRow344Reversals (j.val - 344) == 1)
    (blockIndex 344, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 344 (by decide)] using hk)
theorem RouteRow346Valid (j : Fin 376) (h : 346 ≤ j.val) :
    let route := (RouteRow346[j.val - 346]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 346, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 346 < 30 := @Nat.sub_lt_sub_right j.val 376 346 h j.isLt
  let k : Fin 30 := ⟨j.val - 346, hj⟩
  have he : 346 + (j.val - 346) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow346OK k
  unfold RouteRow346Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow346[j.val - 346]?.getD default)
    (packedImage 1 RouteRow346Reversals (j.val - 346) == 1)
    (blockIndex 346, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 346 (by decide)] using hk)
theorem RouteRow347Valid (j : Fin 376) (h : 347 ≤ j.val) :
    let route := (RouteRow347[j.val - 347]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 347, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 347 < 29 := @Nat.sub_lt_sub_right j.val 376 347 h j.isLt
  let k : Fin 29 := ⟨j.val - 347, hj⟩
  have he : 347 + (j.val - 347) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow347OK k
  unfold RouteRow347Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow347[j.val - 347]?.getD default)
    (packedImage 1 RouteRow347Reversals (j.val - 347) == 1)
    (blockIndex 347, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 347 (by decide)] using hk)
theorem RouteRow348Valid (j : Fin 376) (h : 348 ≤ j.val) :
    let route := (RouteRow348[j.val - 348]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 348, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 348 < 28 := @Nat.sub_lt_sub_right j.val 376 348 h j.isLt
  let k : Fin 28 := ⟨j.val - 348, hj⟩
  have he : 348 + (j.val - 348) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow348OK k
  unfold RouteRow348Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow348[j.val - 348]?.getD default)
    (packedImage 1 RouteRow348Reversals (j.val - 348) == 1)
    (blockIndex 348, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 348 (by decide)] using hk)
theorem RouteRow350Valid (j : Fin 376) (h : 350 ≤ j.val) :
    let route := (RouteRow350[j.val - 350]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 350, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 350 < 26 := @Nat.sub_lt_sub_right j.val 376 350 h j.isLt
  let k : Fin 26 := ⟨j.val - 350, hj⟩
  have he : 350 + (j.val - 350) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow350OK k
  unfold RouteRow350Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow350[j.val - 350]?.getD default)
    (packedImage 1 RouteRow350Reversals (j.val - 350) == 1)
    (blockIndex 350, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 350 (by decide)] using hk)
theorem RouteRow363Valid (j : Fin 376) (h : 363 ≤ j.val) :
    let route := (RouteRow363[j.val - 363]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 363, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 363 < 13 := @Nat.sub_lt_sub_right j.val 376 363 h j.isLt
  let k : Fin 13 := ⟨j.val - 363, hj⟩
  have he : 363 + (j.val - 363) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow363OK k
  unfold RouteRow363Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow363[j.val - 363]?.getD default)
    (packedImage 1 RouteRow363Reversals (j.val - 363) == 1)
    (blockIndex 363, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 363 (by decide)] using hk)
theorem RouteRow364Valid (j : Fin 376) (h : 364 ≤ j.val) :
    let route := (RouteRow364[j.val - 364]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 364, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 364 < 12 := @Nat.sub_lt_sub_right j.val 376 364 h j.isLt
  let k : Fin 12 := ⟨j.val - 364, hj⟩
  have he : 364 + (j.val - 364) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow364OK k
  unfold RouteRow364Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow364[j.val - 364]?.getD default)
    (packedImage 1 RouteRow364Reversals (j.val - 364) == 1)
    (blockIndex 364, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 364 (by decide)] using hk)
theorem RouteRow366Valid (j : Fin 376) (h : 366 ≤ j.val) :
    let route := (RouteRow366[j.val - 366]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 366, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 366 < 10 := @Nat.sub_lt_sub_right j.val 376 366 h j.isLt
  let k : Fin 10 := ⟨j.val - 366, hj⟩
  have he : 366 + (j.val - 366) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow366OK k
  unfold RouteRow366Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow366[j.val - 366]?.getD default)
    (packedImage 1 RouteRow366Reversals (j.val - 366) == 1)
    (blockIndex 366, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 366 (by decide)] using hk)
theorem RouteRow367Valid (j : Fin 376) (h : 367 ≤ j.val) :
    let route := (RouteRow367[j.val - 367]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 367, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 367 < 9 := @Nat.sub_lt_sub_right j.val 376 367 h j.isLt
  let k : Fin 9 := ⟨j.val - 367, hj⟩
  have he : 367 + (j.val - 367) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow367OK k
  unfold RouteRow367Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow367[j.val - 367]?.getD default)
    (packedImage 1 RouteRow367Reversals (j.val - 367) == 1)
    (blockIndex 367, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 367 (by decide)] using hk)
theorem RouteRow372Valid (j : Fin 376) (h : 372 ≤ j.val) :
    let route := (RouteRow372[j.val - 372]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 372, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 372 < 4 := @Nat.sub_lt_sub_right j.val 376 372 h j.isLt
  let k : Fin 4 := ⟨j.val - 372, hj⟩
  have he : 372 + (j.val - 372) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow372OK k
  unfold RouteRow372Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow372[j.val - 372]?.getD default)
    (packedImage 1 RouteRow372Reversals (j.val - 372) == 1)
    (blockIndex 372, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 372 (by decide)] using hk)
theorem RouteRow373Valid (j : Fin 376) (h : 373 ≤ j.val) :
    let route := (RouteRow373[j.val - 373]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 373, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 373 < 3 := @Nat.sub_lt_sub_right j.val 376 373 h j.isLt
  let k : Fin 3 := ⟨j.val - 373, hj⟩
  have he : 373 + (j.val - 373) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow373OK k
  unfold RouteRow373Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow373[j.val - 373]?.getD default)
    (packedImage 1 RouteRow373Reversals (j.val - 373) == 1)
    (blockIndex 373, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 373 (by decide)] using hk)
theorem RouteRow375Valid (j : Fin 376) (h : 375 ≤ j.val) :
    let route := (RouteRow375[j.val - 375]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 375, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 375 < 1 := @Nat.sub_lt_sub_right j.val 376 375 h j.isLt
  let k : Fin 1 := ⟨j.val - 375, hj⟩
  have he : 375 + (j.val - 375) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow375OK k
  unfold RouteRow375Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow375[j.val - 375]?.getD default)
    (packedImage 1 RouteRow375Reversals (j.val - 375) == 1)
    (blockIndex 375, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 375 (by decide)] using hk)

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 376) : Fin 140 × List (Fin 2) :=
  (if i.val < 188 then (if i.val < 94 then (if i.val < 47 then (if i.val < 23 then (if i.val <
    11 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then (0, []) else (1, [])) else
    (if i.val < 3 then (1, [0]) else (if i.val < 4 then (2, []) else (1, [1])))) else (if i.val
    < 8 then (if i.val < 6 then (1, [1, 0]) else (if i.val < 7 then (2, [1]) else (3, []))) else
    (if i.val < 9 then (4, []) else (if i.val < 10 then (5, []) else (6, []))))) else (if i.val
    < 17 then (if i.val < 14 then (if i.val < 12 then (7, []) else (if i.val < 13 then (6, [0])
    else (7, [0]))) else (if i.val < 15 then (8, []) else (if i.val < 16 then (9, []) else (10,
    [])))) else (if i.val < 20 then (if i.val < 18 then (11, []) else (if i.val < 19 then (12, [
    ]) else (11, [0]))) else (if i.val < 21 then (12, [0]) else (if i.val < 22 then (13, [])
    else (14, [])))))) else (if i.val < 35 then (if i.val < 29 then (if i.val < 26 then (if
    i.val < 24 then (15, []) else (if i.val < 25 then (16, []) else (4, [1]))) else (if i.val <
    27 then (5, [1]) else (if i.val < 28 then (11, [1]) else (12, [1])))) else (if i.val < 32
    then (if i.val < 30 then (11, [1, 0]) else (if i.val < 31 then (12, [1, 0]) else (13, [1])))
    else (if i.val < 33 then (14, [1]) else (if i.val < 34 then (6, [1]) else (7, [1]))))) else
    (if i.val < 41 then (if i.val < 38 then (if i.val < 36 then (6, [1, 0]) else (if i.val < 37
    then (7, [1, 0]) else (8, [1]))) else (if i.val < 39 then (9, [1]) else (if i.val < 40 then
    (10, [1]) else (15, [1])))) else (if i.val < 44 then (if i.val < 42 then (16, [1]) else (if
    i.val < 43 then (17, []) else (18, []))) else (if i.val < 45 then (18, [0]) else (if i.val <
    46 then (19, []) else (20, []))))))) else (if i.val < 70 then (if i.val < 58 then (if i.val
    < 52 then (if i.val < 49 then (if i.val < 48 then (18, [1]) else (18, [1, 0])) else (if
    i.val < 50 then (19, [1]) else (if i.val < 51 then (20, [1]) else (21, [])))) else (if i.val
    < 55 then (if i.val < 53 then (22, []) else (if i.val < 54 then (23, []) else (24, [])))
    else (if i.val < 56 then (25, []) else (if i.val < 57 then (26, []) else (27, []))))) else
    (if i.val < 64 then (if i.val < 61 then (if i.val < 59 then (28, []) else (if i.val < 60
    then (29, []) else (24, [1]))) else (if i.val < 62 then (25, [1]) else (if i.val < 63 then
    (26, [1]) else (27, [1])))) else (if i.val < 67 then (if i.val < 65 then (28, [1]) else (if
    i.val < 66 then (29, [1]) else (30, []))) else (if i.val < 68 then (31, []) else (if i.val <
    69 then (32, []) else (33, [])))))) else (if i.val < 82 then (if i.val < 76 then (if i.val <
    73 then (if i.val < 71 then (34, []) else (if i.val < 72 then (35, []) else (36, []))) else
    (if i.val < 74 then (37, []) else (if i.val < 75 then (38, []) else (39, [])))) else (if
    i.val < 79 then (if i.val < 77 then (40, []) else (if i.val < 78 then (41, []) else (42, [
    ]))) else (if i.val < 80 then (33, [1]) else (if i.val < 81 then (38, [1]) else (39, [1
    ]))))) else (if i.val < 88 then (if i.val < 85 then (if i.val < 83 then (40, [1]) else (if
    i.val < 84 then (34, [1]) else (35, [1]))) else (if i.val < 86 then (36, [1]) else (if i.val
    < 87 then (37, [1]) else (41, [1])))) else (if i.val < 91 then (if i.val < 89 then (42, [1])
    else (if i.val < 90 then (43, []) else (44, []))) else (if i.val < 92 then (45, []) else (if
    i.val < 93 then (46, []) else (47, [])))))))) else (if i.val < 141 then (if i.val < 117 then
    (if i.val < 105 then (if i.val < 99 then (if i.val < 96 then (if i.val < 95 then (44, [1])
    else (45, [1])) else (if i.val < 97 then (46, [1]) else (if i.val < 98 then (47, [1]) else
    (48, [])))) else (if i.val < 102 then (if i.val < 100 then (49, []) else (if i.val < 101
    then (22, [0]) else (23, [0]))) else (if i.val < 103 then (26, [0]) else (if i.val < 104
    then (27, [0]) else (24, [0]))))) else (if i.val < 111 then (if i.val < 108 then (if i.val <
    106 then (25, [0]) else (if i.val < 107 then (28, [0]) else (29, [0]))) else (if i.val < 109
    then (26, [1, 0]) else (if i.val < 110 then (27, [1, 0]) else (24, [1, 0])))) else (if i.val
    < 114 then (if i.val < 112 then (25, [1, 0]) else (if i.val < 113 then (28, [1, 0]) else
    (29, [1, 0]))) else (if i.val < 115 then (30, [0]) else (if i.val < 116 then (31, [0]) else
    (32, [0])))))) else (if i.val < 129 then (if i.val < 123 then (if i.val < 120 then (if i.val
    < 118 then (33, [0]) else (if i.val < 119 then (35, [0]) else (34, [0]))) else (if i.val <
    121 then (36, [0]) else (if i.val < 122 then (37, [0]) else (39, [0])))) else (if i.val <
    126 then (if i.val < 124 then (38, [0]) else (if i.val < 125 then (40, [0]) else (41, [0])))
    else (if i.val < 127 then (42, [0]) else (if i.val < 128 then (33, [1, 0]) else (39, [1, 0
    ]))))) else (if i.val < 135 then (if i.val < 132 then (if i.val < 130 then (38, [1, 0]) else
    (if i.val < 131 then (40, [1, 0]) else (35, [1, 0]))) else (if i.val < 133 then (34, [1, 0])
    else (if i.val < 134 then (36, [1, 0]) else (37, [1, 0])))) else (if i.val < 138 then (if
    i.val < 136 then (41, [1, 0]) else (if i.val < 137 then (42, [1, 0]) else (43, [0]))) else
    (if i.val < 139 then (45, [0]) else (if i.val < 140 then (44, [0]) else (46, [0]))))))) else
    (if i.val < 164 then (if i.val < 152 then (if i.val < 146 then (if i.val < 143 then (if
    i.val < 142 then (47, [0]) else (45, [1, 0])) else (if i.val < 144 then (44, [1, 0]) else
    (if i.val < 145 then (46, [1, 0]) else (47, [1, 0])))) else (if i.val < 149 then (if i.val <
    147 then (48, [0]) else (if i.val < 148 then (49, [0]) else (50, []))) else (if i.val < 150
    then (51, []) else (if i.val < 151 then (51, [0]) else (52, []))))) else (if i.val < 158
    then (if i.val < 155 then (if i.val < 153 then (51, [1]) else (if i.val < 154 then (51, [1,
    0]) else (52, [1]))) else (if i.val < 156 then (53, []) else (if i.val < 157 then (54, [])
    else (54, [0])))) else (if i.val < 161 then (if i.val < 159 then (55, []) else (if i.val <
    160 then (56, []) else (56, [0]))) else (if i.val < 162 then (57, []) else (if i.val < 163
    then (58, []) else (59, [])))))) else (if i.val < 176 then (if i.val < 170 then (if i.val <
    167 then (if i.val < 165 then (59, [0]) else (if i.val < 166 then (60, []) else (61, [])))
    else (if i.val < 168 then (62, []) else (if i.val < 169 then (62, [0]) else (55, [1]))))
    else (if i.val < 173 then (if i.val < 171 then (59, [1]) else (if i.val < 172 then (59, [1,
    0]) else (60, [1]))) else (if i.val < 174 then (56, [1]) else (if i.val < 175 then (56, [1,
    0]) else (57, [1]))))) else (if i.val < 182 then (if i.val < 179 then (if i.val < 177 then
    (58, [1]) else (if i.val < 178 then (61, [1]) else (62, [1]))) else (if i.val < 180 then
    (62, [1, 0]) else (if i.val < 181 then (63, []) else (64, [])))) else (if i.val < 185 then
    (if i.val < 183 then (64, [0]) else (if i.val < 184 then (65, []) else (66, []))) else (if
    i.val < 186 then (64, [1]) else (if i.val < 187 then (64, [1, 0]) else (65, [1])))))))))
    else (if i.val < 282 then (if i.val < 235 then (if i.val < 211 then (if i.val < 199 then (if
    i.val < 193 then (if i.val < 190 then (if i.val < 189 then (66, [1]) else (67, [])) else (if
    i.val < 191 then (68, []) else (if i.val < 192 then (68, [0]) else (69, [])))) else (if
    i.val < 196 then (if i.val < 194 then (70, []) else (if i.val < 195 then (71, []) else (72,
    []))) else (if i.val < 197 then (71, [0]) else (if i.val < 198 then (72, [0]) else (73, [
    ]))))) else (if i.val < 205 then (if i.val < 202 then (if i.val < 200 then (74, []) else (if
    i.val < 201 then (71, [1]) else (72, [1]))) else (if i.val < 203 then (71, [1, 0]) else (if
    i.val < 204 then (72, [1, 0]) else (73, [1])))) else (if i.val < 208 then (if i.val < 206
    then (74, [1]) else (if i.val < 207 then (75, []) else (76, []))) else (if i.val < 209 then
    (77, []) else (if i.val < 210 then (78, []) else (79, [])))))) else (if i.val < 223 then (if
    i.val < 217 then (if i.val < 214 then (if i.val < 212 then (79, [0]) else (if i.val < 213
    then (80, []) else (81, []))) else (if i.val < 215 then (82, []) else (if i.val < 216 then
    (82, [0]) else (83, [])))) else (if i.val < 220 then (if i.val < 218 then (84, []) else (if
    i.val < 219 then (85, []) else (78, [1]))) else (if i.val < 221 then (82, [1]) else (if
    i.val < 222 then (82, [1, 0]) else (83, [1]))))) else (if i.val < 229 then (if i.val < 226
    then (if i.val < 224 then (79, [1]) else (if i.val < 225 then (79, [1, 0]) else (80, [1])))
    else (if i.val < 227 then (81, [1]) else (if i.val < 228 then (84, [1]) else (85, [1]))))
    else (if i.val < 232 then (if i.val < 230 then (86, []) else (if i.val < 231 then (87, [])
    else (87, [0]))) else (if i.val < 233 then (88, []) else (if i.val < 234 then (89, []) else
    (87, [1]))))))) else (if i.val < 258 then (if i.val < 246 then (if i.val < 240 then (if
    i.val < 237 then (if i.val < 236 then (87, [1, 0]) else (88, [1])) else (if i.val < 238 then
    (89, [1]) else (if i.val < 239 then (90, []) else (91, [])))) else (if i.val < 243 then (if
    i.val < 241 then (92, []) else (if i.val < 242 then (93, []) else (94, []))) else (if i.val
    < 244 then (95, []) else (if i.val < 245 then (93, [1]) else (94, [1]))))) else (if i.val <
    252 then (if i.val < 249 then (if i.val < 247 then (95, [1]) else (if i.val < 248 then (96,
    []) else (97, []))) else (if i.val < 250 then (98, []) else (if i.val < 251 then (99, [])
    else (100, [])))) else (if i.val < 255 then (if i.val < 253 then (101, []) else (if i.val <
    254 then (102, []) else (103, []))) else (if i.val < 256 then (104, []) else (if i.val < 257
    then (105, []) else (106, [])))))) else (if i.val < 270 then (if i.val < 264 then (if i.val
    < 261 then (if i.val < 259 then (107, []) else (if i.val < 260 then (108, []) else (109, [
    ]))) else (if i.val < 262 then (99, [1]) else (if i.val < 263 then (104, [1]) else (105, [1
    ])))) else (if i.val < 267 then (if i.val < 265 then (106, [1]) else (if i.val < 266 then
    (100, [1]) else (101, [1]))) else (if i.val < 268 then (102, [1]) else (if i.val < 269 then
    (103, [1]) else (107, [1]))))) else (if i.val < 276 then (if i.val < 273 then (if i.val <
    271 then (108, [1]) else (if i.val < 272 then (109, [1]) else (110, []))) else (if i.val <
    274 then (111, []) else (if i.val < 275 then (112, []) else (113, [])))) else (if i.val <
    279 then (if i.val < 277 then (114, []) else (if i.val < 278 then (111, [1]) else (112, [1
    ]))) else (if i.val < 280 then (113, [1]) else (if i.val < 281 then (114, [1]) else (115, [
    ])))))))) else (if i.val < 329 then (if i.val < 305 then (if i.val < 293 then (if i.val <
    287 then (if i.val < 284 then (if i.val < 283 then (116, []) else (117, [])) else (if i.val
    < 285 then (92, [0]) else (if i.val < 286 then (94, [0]) else (93, [0])))) else (if i.val <
    290 then (if i.val < 288 then (95, [0]) else (if i.val < 289 then (94, [1, 0]) else (93, [1,
    0]))) else (if i.val < 291 then (95, [1, 0]) else (if i.val < 292 then (96, [0]) else (97, [
    0]))))) else (if i.val < 299 then (if i.val < 296 then (if i.val < 294 then (98, [0]) else
    (if i.val < 295 then (99, [0]) else (101, [0]))) else (if i.val < 297 then (100, [0]) else
    (if i.val < 298 then (102, [0]) else (103, [0])))) else (if i.val < 302 then (if i.val < 300
    then (105, [0]) else (if i.val < 301 then (104, [0]) else (106, [0]))) else (if i.val < 303
    then (107, [0]) else (if i.val < 304 then (108, [0]) else (109, [0])))))) else (if i.val <
    317 then (if i.val < 311 then (if i.val < 308 then (if i.val < 306 then (99, [1, 0]) else
    (if i.val < 307 then (105, [1, 0]) else (104, [1, 0]))) else (if i.val < 309 then (106, [1,
    0]) else (if i.val < 310 then (101, [1, 0]) else (100, [1, 0])))) else (if i.val < 314 then
    (if i.val < 312 then (102, [1, 0]) else (if i.val < 313 then (103, [1, 0]) else (107, [1, 0
    ]))) else (if i.val < 315 then (108, [1, 0]) else (if i.val < 316 then (109, [1, 0]) else
    (110, [0]))))) else (if i.val < 323 then (if i.val < 320 then (if i.val < 318 then (112, [0
    ]) else (if i.val < 319 then (111, [0]) else (113, [0]))) else (if i.val < 321 then (114, [0
    ]) else (if i.val < 322 then (112, [1, 0]) else (111, [1, 0])))) else (if i.val < 326 then
    (if i.val < 324 then (113, [1, 0]) else (if i.val < 325 then (114, [1, 0]) else (115, [0])))
    else (if i.val < 327 then (116, [0]) else (if i.val < 328 then (117, [0]) else (118, [
    ]))))))) else (if i.val < 352 then (if i.val < 340 then (if i.val < 334 then (if i.val < 331
    then (if i.val < 330 then (119, []) else (119, [0])) else (if i.val < 332 then (120, [])
    else (if i.val < 333 then (119, [1]) else (119, [1, 0])))) else (if i.val < 337 then (if
    i.val < 335 then (120, [1]) else (if i.val < 336 then (121, []) else (122, []))) else (if
    i.val < 338 then (122, [0]) else (if i.val < 339 then (123, []) else (124, []))))) else (if
    i.val < 346 then (if i.val < 343 then (if i.val < 341 then (125, []) else (if i.val < 342
    then (125, [0]) else (126, []))) else (if i.val < 344 then (127, []) else (if i.val < 345
    then (128, []) else (128, [0])))) else (if i.val < 349 then (if i.val < 347 then (129, [])
    else (if i.val < 348 then (130, []) else (131, []))) else (if i.val < 350 then (131, [0])
    else (if i.val < 351 then (132, []) else (124, [1])))))) else (if i.val < 364 then (if i.val
    < 358 then (if i.val < 355 then (if i.val < 353 then (128, [1]) else (if i.val < 354 then
    (128, [1, 0]) else (129, [1]))) else (if i.val < 356 then (125, [1]) else (if i.val < 357
    then (125, [1, 0]) else (126, [1])))) else (if i.val < 361 then (if i.val < 359 then (127, [
    1]) else (if i.val < 360 then (130, [1]) else (131, [1]))) else (if i.val < 362 then (131, [
    1, 0]) else (if i.val < 363 then (132, [1]) else (133, []))))) else (if i.val < 370 then (if
    i.val < 367 then (if i.val < 365 then (134, []) else (if i.val < 366 then (134, [0]) else
    (135, []))) else (if i.val < 368 then (136, []) else (if i.val < 369 then (134, [1]) else
    (134, [1, 0])))) else (if i.val < 373 then (if i.val < 371 then (135, [1]) else (if i.val <
    372 then (136, [1]) else (137, []))) else (if i.val < 374 then (138, []) else (if i.val <
    375 then (138, [0]) else (139, []))))))))))

local notation "baseIndex" => Fin.ofNat _

/-- The base flag positions from which row routes begin. -/
def bases (i : Fin 140) : Fin 376 :=
  (if i.val < 70 then (if i.val < 35 then (if i.val < 17 then (if i.val < 8 then (if i.val < 4
    then (if i.val < 2 then (if i.val < 1 then baseIndex 0 else baseIndex 1) else (if i.val <
    3 then baseIndex 3 else baseIndex 7)) else (if i.val < 6 then (if i.val < 5 then
    baseIndex 8 else baseIndex 9) else (if i.val < 7 then baseIndex 10 else baseIndex 11)))
    else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then baseIndex 14 else
    baseIndex 15) else (if i.val < 11 then baseIndex 16 else baseIndex 17)) else (if i.val <
    14 then (if i.val < 13 then baseIndex 18 else baseIndex 21) else (if i.val < 15 then
    baseIndex 22 else (if i.val < 16 then baseIndex 23 else baseIndex 24))))) else (if i.val
    < 26 then (if i.val < 21 then (if i.val < 19 then (if i.val < 18 then baseIndex 42 else
    baseIndex 43) else (if i.val < 20 then baseIndex 45 else baseIndex 46)) else (if i.val <
    23 then (if i.val < 22 then baseIndex 51 else baseIndex 52) else (if i.val < 24 then
    baseIndex 53 else (if i.val < 25 then baseIndex 54 else baseIndex 55)))) else (if i.val <
    30 then (if i.val < 28 then (if i.val < 27 then baseIndex 56 else baseIndex 57) else (if
    i.val < 29 then baseIndex 58 else baseIndex 59)) else (if i.val < 32 then (if i.val < 31
    then baseIndex 66 else baseIndex 67) else (if i.val < 33 then baseIndex 68 else (if i.val
    < 34 then baseIndex 69 else baseIndex 70)))))) else (if i.val < 52 then (if i.val < 43
    then (if i.val < 39 then (if i.val < 37 then (if i.val < 36 then baseIndex 71 else
    baseIndex 72) else (if i.val < 38 then baseIndex 73 else baseIndex 74)) else (if i.val <
    41 then (if i.val < 40 then baseIndex 75 else baseIndex 76) else (if i.val < 42 then
    baseIndex 77 else baseIndex 78))) else (if i.val < 47 then (if i.val < 45 then (if i.val <
    44 then baseIndex 89 else baseIndex 90) else (if i.val < 46 then baseIndex 91 else
    baseIndex 92)) else (if i.val < 49 then (if i.val < 48 then baseIndex 93 else baseIndex
    98) else (if i.val < 50 then baseIndex 99 else (if i.val < 51 then baseIndex 148 else
    baseIndex 149))))) else (if i.val < 61 then (if i.val < 56 then (if i.val < 54 then (if
    i.val < 53 then baseIndex 151 else baseIndex 155) else (if i.val < 55 then baseIndex 156
    else baseIndex 158)) else (if i.val < 58 then (if i.val < 57 then baseIndex 159 else
    baseIndex 161) else (if i.val < 59 then baseIndex 162 else (if i.val < 60 then baseIndex
    163 else baseIndex 165)))) else (if i.val < 65 then (if i.val < 63 then (if i.val < 62 then
    baseIndex 166 else baseIndex 167) else (if i.val < 64 then baseIndex 180 else baseIndex
    181)) else (if i.val < 67 then (if i.val < 66 then baseIndex 183 else baseIndex 184) else
    (if i.val < 68 then baseIndex 189 else (if i.val < 69 then baseIndex 190 else baseIndex
    192))))))) else (if i.val < 105 then (if i.val < 87 then (if i.val < 78 then (if i.val < 74
    then (if i.val < 72 then (if i.val < 71 then baseIndex 193 else baseIndex 194) else (if
    i.val < 73 then baseIndex 195 else baseIndex 198)) else (if i.val < 76 then (if i.val < 75
    then baseIndex 199 else baseIndex 206) else (if i.val < 77 then baseIndex 207 else
    baseIndex 208))) else (if i.val < 82 then (if i.val < 80 then (if i.val < 79 then
    baseIndex 209 else baseIndex 210) else (if i.val < 81 then baseIndex 212 else baseIndex
    213)) else (if i.val < 84 then (if i.val < 83 then baseIndex 214 else baseIndex 216) else
    (if i.val < 85 then baseIndex 217 else (if i.val < 86 then baseIndex 218 else baseIndex
    229))))) else (if i.val < 96 then (if i.val < 91 then (if i.val < 89 then (if i.val < 88
    then baseIndex 230 else baseIndex 232) else (if i.val < 90 then baseIndex 233 else
    baseIndex 238)) else (if i.val < 93 then (if i.val < 92 then baseIndex 239 else baseIndex
    240) else (if i.val < 94 then baseIndex 241 else (if i.val < 95 then baseIndex 242 else
    baseIndex 243)))) else (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then
    baseIndex 247 else baseIndex 248) else (if i.val < 99 then baseIndex 249 else baseIndex
    250)) else (if i.val < 102 then (if i.val < 101 then baseIndex 251 else baseIndex 252)
    else (if i.val < 103 then baseIndex 253 else (if i.val < 104 then baseIndex 254 else
    baseIndex 255)))))) else (if i.val < 122 then (if i.val < 113 then (if i.val < 109 then (if
    i.val < 107 then (if i.val < 106 then baseIndex 256 else baseIndex 257) else (if i.val <
    108 then baseIndex 258 else baseIndex 259)) else (if i.val < 111 then (if i.val < 110 then
    baseIndex 260 else baseIndex 272) else (if i.val < 112 then baseIndex 273 else baseIndex
    274))) else (if i.val < 117 then (if i.val < 115 then (if i.val < 114 then baseIndex 275
    else baseIndex 276) else (if i.val < 116 then baseIndex 281 else baseIndex 282)) else (if
    i.val < 119 then (if i.val < 118 then baseIndex 283 else baseIndex 328) else (if i.val <
    120 then baseIndex 329 else (if i.val < 121 then baseIndex 331 else baseIndex 335)))))
    else (if i.val < 131 then (if i.val < 126 then (if i.val < 124 then (if i.val < 123 then
    baseIndex 336 else baseIndex 338) else (if i.val < 125 then baseIndex 339 else baseIndex
    340)) else (if i.val < 128 then (if i.val < 127 then baseIndex 342 else baseIndex 343)
    else (if i.val < 129 then baseIndex 344 else (if i.val < 130 then baseIndex 346 else
    baseIndex 347)))) else (if i.val < 135 then (if i.val < 133 then (if i.val < 132 then
    baseIndex 348 else baseIndex 350) else (if i.val < 134 then baseIndex 363 else baseIndex
    364)) else (if i.val < 137 then (if i.val < 136 then baseIndex 366 else baseIndex 367)
    else (if i.val < 138 then baseIndex 372 else (if i.val < 139 then baseIndex 373 else
    baseIndex 375))))))))

/-- The base flag position of the selected flag's row route. -/
def firstBase (i : Fin 376) : Fin 376 := bases (firstRoute i).1

/-- The validity condition for the selected row route's first flag. -/
abbrev firstClassCheck (i : Fin 376) : Prop :=
  (sizedRun flagsSize actions (firstRoute i).2 i i).1.val = (firstBase i).val ∧ firstBase i ≤ i ∧
    ∀ g, firstBase (sizedImage flagsSize actions g i) = firstBase i

theorem firstClassPart0 : ∀ i : Fin (indexSliceWidth 376 (0 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (0 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart1 : ∀ i : Fin (indexSliceWidth 376 (1 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (1 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart2 : ∀ i : Fin (indexSliceWidth 376 (2 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (2 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart3 : ∀ i : Fin (indexSliceWidth 376 (3 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (3 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart4 : ∀ i : Fin (indexSliceWidth 376 (4 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (4 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart5 : ∀ i : Fin (indexSliceWidth 376 (5 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (5 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart6 : ∀ i : Fin (indexSliceWidth 376 (6 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (6 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart7 : ∀ i : Fin (indexSliceWidth 376 (7 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (7 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart8 : ∀ i : Fin (indexSliceWidth 376 (8 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (8 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart9 : ∀ i : Fin (indexSliceWidth 376 (9 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (9 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart10 : ∀ i : Fin (indexSliceWidth 376 (10 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (10 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart11 : ∀ i : Fin (indexSliceWidth 376 (11 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (11 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart12 : ∀ i : Fin (indexSliceWidth 376 (12 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (12 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart13 : ∀ i : Fin (indexSliceWidth 376 (13 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (13 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart14 : ∀ i : Fin (indexSliceWidth 376 (14 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (14 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart15 : ∀ i : Fin (indexSliceWidth 376 (15 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (15 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart16 : ∀ i : Fin (indexSliceWidth 376 (16 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (16 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart17 : ∀ i : Fin (indexSliceWidth 376 (17 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (17 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart18 : ∀ i : Fin (indexSliceWidth 376 (18 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (18 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart19 : ∀ i : Fin (indexSliceWidth 376 (19 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (19 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart20 : ∀ i : Fin (indexSliceWidth 376 (20 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (20 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart21 : ∀ i : Fin (indexSliceWidth 376 (21 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (21 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart22 : ∀ i : Fin (indexSliceWidth 376 (22 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (22 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart23 : ∀ i : Fin (indexSliceWidth 376 (23 : Fin ((376 + 15) / 16))),
    firstClassCheck (indexFromSlice (23 : Fin ((376 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel

theorem firstClassAll : ∀ i : Fin 376, firstClassCheck i := by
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
  · exact firstClassPart19
  · exact firstClassPart20
  · exact firstClassPart21
  · exact firstClassPart22
  · exact firstClassPart23

/-- The cell routes for the selected base flag positions. -/
def routeRows (i : Fin 140) : Array (Route 2) :=
  (if i.val < 70 then (if i.val < 35 then (if i.val < 17 then (if i.val < 8 then (if i.val < 4
    then (if i.val < 2 then (if i.val < 1 then RouteRow000 else RouteRow001) else (if i.val < 3
    then RouteRow003 else RouteRow007)) else (if i.val < 6 then (if i.val < 5 then RouteRow008
    else RouteRow009) else (if i.val < 7 then RouteRow010 else RouteRow011))) else (if i.val <
    12 then (if i.val < 10 then (if i.val < 9 then RouteRow014 else RouteRow015) else (if i.val
    < 11 then RouteRow016 else RouteRow017)) else (if i.val < 14 then (if i.val < 13 then
    RouteRow018 else RouteRow021) else (if i.val < 15 then RouteRow022 else (if i.val < 16 then
    RouteRow023 else RouteRow024))))) else (if i.val < 26 then (if i.val < 21 then (if i.val <
    19 then (if i.val < 18 then RouteRow042 else RouteRow043) else (if i.val < 20 then
    RouteRow045 else RouteRow046)) else (if i.val < 23 then (if i.val < 22 then RouteRow051 else
    RouteRow052) else (if i.val < 24 then RouteRow053 else (if i.val < 25 then RouteRow054 else
    RouteRow055)))) else (if i.val < 30 then (if i.val < 28 then (if i.val < 27 then RouteRow056
    else RouteRow057) else (if i.val < 29 then RouteRow058 else RouteRow059)) else (if i.val <
    32 then (if i.val < 31 then RouteRow066 else RouteRow067) else (if i.val < 33 then
    RouteRow068 else (if i.val < 34 then RouteRow069 else RouteRow070)))))) else (if i.val < 52
    then (if i.val < 43 then (if i.val < 39 then (if i.val < 37 then (if i.val < 36 then
    RouteRow071 else RouteRow072) else (if i.val < 38 then RouteRow073 else RouteRow074)) else
    (if i.val < 41 then (if i.val < 40 then RouteRow075 else RouteRow076) else (if i.val < 42
    then RouteRow077 else RouteRow078))) else (if i.val < 47 then (if i.val < 45 then (if i.val
    < 44 then RouteRow089 else RouteRow090) else (if i.val < 46 then RouteRow091 else
    RouteRow092)) else (if i.val < 49 then (if i.val < 48 then RouteRow093 else RouteRow098)
    else (if i.val < 50 then RouteRow099 else (if i.val < 51 then RouteRow148 else
    RouteRow149))))) else (if i.val < 61 then (if i.val < 56 then (if i.val < 54 then (if i.val
    < 53 then RouteRow151 else RouteRow155) else (if i.val < 55 then RouteRow156 else
    RouteRow158)) else (if i.val < 58 then (if i.val < 57 then RouteRow159 else RouteRow161)
    else (if i.val < 59 then RouteRow162 else (if i.val < 60 then RouteRow163 else
    RouteRow165)))) else (if i.val < 65 then (if i.val < 63 then (if i.val < 62 then RouteRow166
    else RouteRow167) else (if i.val < 64 then RouteRow180 else RouteRow181)) else (if i.val <
    67 then (if i.val < 66 then RouteRow183 else RouteRow184) else (if i.val < 68 then
    RouteRow189 else (if i.val < 69 then RouteRow190 else RouteRow192))))))) else (if i.val <
    105 then (if i.val < 87 then (if i.val < 78 then (if i.val < 74 then (if i.val < 72 then (if
    i.val < 71 then RouteRow193 else RouteRow194) else (if i.val < 73 then RouteRow195 else
    RouteRow198)) else (if i.val < 76 then (if i.val < 75 then RouteRow199 else RouteRow206)
    else (if i.val < 77 then RouteRow207 else RouteRow208))) else (if i.val < 82 then (if i.val
    < 80 then (if i.val < 79 then RouteRow209 else RouteRow210) else (if i.val < 81 then
    RouteRow212 else RouteRow213)) else (if i.val < 84 then (if i.val < 83 then RouteRow214 else
    RouteRow216) else (if i.val < 85 then RouteRow217 else (if i.val < 86 then RouteRow218 else
    RouteRow229))))) else (if i.val < 96 then (if i.val < 91 then (if i.val < 89 then (if i.val
    < 88 then RouteRow230 else RouteRow232) else (if i.val < 90 then RouteRow233 else
    RouteRow238)) else (if i.val < 93 then (if i.val < 92 then RouteRow239 else RouteRow240)
    else (if i.val < 94 then RouteRow241 else (if i.val < 95 then RouteRow242 else
    RouteRow243)))) else (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then
    RouteRow247 else RouteRow248) else (if i.val < 99 then RouteRow249 else RouteRow250)) else
    (if i.val < 102 then (if i.val < 101 then RouteRow251 else RouteRow252) else (if i.val < 103
    then RouteRow253 else (if i.val < 104 then RouteRow254 else RouteRow255)))))) else (if i.val
    < 122 then (if i.val < 113 then (if i.val < 109 then (if i.val < 107 then (if i.val < 106
    then RouteRow256 else RouteRow257) else (if i.val < 108 then RouteRow258 else RouteRow259))
    else (if i.val < 111 then (if i.val < 110 then RouteRow260 else RouteRow272) else (if i.val
    < 112 then RouteRow273 else RouteRow274))) else (if i.val < 117 then (if i.val < 115 then
    (if i.val < 114 then RouteRow275 else RouteRow276) else (if i.val < 116 then RouteRow281
    else RouteRow282)) else (if i.val < 119 then (if i.val < 118 then RouteRow283 else
    RouteRow328) else (if i.val < 120 then RouteRow329 else (if i.val < 121 then RouteRow331
    else RouteRow335))))) else (if i.val < 131 then (if i.val < 126 then (if i.val < 124 then
    (if i.val < 123 then RouteRow336 else RouteRow338) else (if i.val < 125 then RouteRow339
    else RouteRow340)) else (if i.val < 128 then (if i.val < 127 then RouteRow342 else
    RouteRow343) else (if i.val < 129 then RouteRow344 else (if i.val < 130 then RouteRow346
    else RouteRow347)))) else (if i.val < 135 then (if i.val < 133 then (if i.val < 132 then
    RouteRow348 else RouteRow350) else (if i.val < 134 then RouteRow363 else RouteRow364)) else
    (if i.val < 137 then (if i.val < 136 then RouteRow366 else RouteRow367) else (if i.val < 138
    then RouteRow372 else (if i.val < 139 then RouteRow373 else RouteRow375))))))))

/-- Read the route to a representative from a base row and column. -/
def rowRoute (a : Fin 140) (j : Fin 376) : Route 2 :=
  ((routeRows a)[j.val - (bases a).val]?).getD default

private theorem rowAt (a : Fin 140) (j : Fin 376)
    (index : ℕ) (row : Array (Route 2)) (h : bases a ≤ j)
    (valid : index ≤ j.val →
      gluingEither (present := flagsPresent) (blockIndex index, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (row[j.val - index]?.getD default)).keys) (bound : index < 376)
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

theorem rowKeys_eq (a : Fin 140) (j : Fin 376) (h : bases a ≤ j) :
    gluingEither (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  fin_cases a
  · exact rowAt _ _ 0 _ h (RouteRow000Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 1 _ h (RouteRow001Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 3 _ h (RouteRow003Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 7 _ h (RouteRow007Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 8 _ h (RouteRow008Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 9 _ h (RouteRow009Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 10 _ h (RouteRow010Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 11 _ h (RouteRow011Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 14 _ h (RouteRow014Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 15 _ h (RouteRow015Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 16 _ h (RouteRow016Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 17 _ h (RouteRow017Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 18 _ h (RouteRow018Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 21 _ h (RouteRow021Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 22 _ h (RouteRow022Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 23 _ h (RouteRow023Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 24 _ h (RouteRow024Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 42 _ h (RouteRow042Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 43 _ h (RouteRow043Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 45 _ h (RouteRow045Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 46 _ h (RouteRow046Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 51 _ h (RouteRow051Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 52 _ h (RouteRow052Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 53 _ h (RouteRow053Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 54 _ h (RouteRow054Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 55 _ h (RouteRow055Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 56 _ h (RouteRow056Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 57 _ h (RouteRow057Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 58 _ h (RouteRow058Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 59 _ h (RouteRow059Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 66 _ h (RouteRow066Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 67 _ h (RouteRow067Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 68 _ h (RouteRow068Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 69 _ h (RouteRow069Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 70 _ h (RouteRow070Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 71 _ h (RouteRow071Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 72 _ h (RouteRow072Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 73 _ h (RouteRow073Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 74 _ h (RouteRow074Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 75 _ h (RouteRow075Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 76 _ h (RouteRow076Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 77 _ h (RouteRow077Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 78 _ h (RouteRow078Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 89 _ h (RouteRow089Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 90 _ h (RouteRow090Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 91 _ h (RouteRow091Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 92 _ h (RouteRow092Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 93 _ h (RouteRow093Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 98 _ h (RouteRow098Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 99 _ h (RouteRow099Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 148 _ h (RouteRow148Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 149 _ h (RouteRow149Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 151 _ h (RouteRow151Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 155 _ h (RouteRow155Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 156 _ h (RouteRow156Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 158 _ h (RouteRow158Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 159 _ h (RouteRow159Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 161 _ h (RouteRow161Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 162 _ h (RouteRow162Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 163 _ h (RouteRow163Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 165 _ h (RouteRow165Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 166 _ h (RouteRow166Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 167 _ h (RouteRow167Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 180 _ h (RouteRow180Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 181 _ h (RouteRow181Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 183 _ h (RouteRow183Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 184 _ h (RouteRow184Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 189 _ h (RouteRow189Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 190 _ h (RouteRow190Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 192 _ h (RouteRow192Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 193 _ h (RouteRow193Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 194 _ h (RouteRow194Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 195 _ h (RouteRow195Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 198 _ h (RouteRow198Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 199 _ h (RouteRow199Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 206 _ h (RouteRow206Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 207 _ h (RouteRow207Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 208 _ h (RouteRow208Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 209 _ h (RouteRow209Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 210 _ h (RouteRow210Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 212 _ h (RouteRow212Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 213 _ h (RouteRow213Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 214 _ h (RouteRow214Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 216 _ h (RouteRow216Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 217 _ h (RouteRow217Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 218 _ h (RouteRow218Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 229 _ h (RouteRow229Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 230 _ h (RouteRow230Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 232 _ h (RouteRow232Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 233 _ h (RouteRow233Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 238 _ h (RouteRow238Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 239 _ h (RouteRow239Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 240 _ h (RouteRow240Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 241 _ h (RouteRow241Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 242 _ h (RouteRow242Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 243 _ h (RouteRow243Valid j) (by decide) (by checked_rfl) (by checked_rfl)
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
  · exact rowAt _ _ 272 _ h (RouteRow272Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 273 _ h (RouteRow273Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 274 _ h (RouteRow274Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 275 _ h (RouteRow275Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 276 _ h (RouteRow276Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 281 _ h (RouteRow281Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 282 _ h (RouteRow282Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 283 _ h (RouteRow283Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 328 _ h (RouteRow328Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 329 _ h (RouteRow329Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 331 _ h (RouteRow331Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 335 _ h (RouteRow335Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 336 _ h (RouteRow336Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 338 _ h (RouteRow338Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 339 _ h (RouteRow339Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 340 _ h (RouteRow340Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 342 _ h (RouteRow342Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 343 _ h (RouteRow343Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 344 _ h (RouteRow344Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 346 _ h (RouteRow346Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 347 _ h (RouteRow347Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 348 _ h (RouteRow348Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 350 _ h (RouteRow350Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 363 _ h (RouteRow363Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 364 _ h (RouteRow364Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 366 _ h (RouteRow366Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 367 _ h (RouteRow367Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 372 _ h (RouteRow372Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 373 _ h (RouteRow373Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 375 _ h (RouteRow375Valid j) (by decide) (by checked_rfl) (by checked_rfl)

/-- Apply the first row route's actions to the specified column position. -/
def firstColumn (i j : Fin 376) : Fin 376 :=
  (sizedRun flagsSize actions (firstRoute i).2 j j).2


/-- Evaluate the same action on a column using its already verified packed images. -/
def fastColumn (i j : Fin 376) : Fin 376 :=
  ⟨(runPacked 376 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 376,
    Nat.mod_lt _ (by decide)⟩

theorem fastColumn_eq (i j : Fin 376) : fastColumn i j = firstColumn i j := by
  apply Fin.ext
  change (runPacked 376 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 376 =
    (sizedRun flagsSize actions (firstRoute i).2 j j).2.val
  exact runPacked_column_eq_sized flagsSize actions packedImages imageTable imageTable_eq
    packedImages_eq (firstRoute i).2 j j

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 376) : Route 2 :=
  if firstBase i ≤ firstBase j then rowRoute (firstRoute i).1 (fastColumn i j)
  else rowRoute (firstRoute j).1 (fastColumn j i)

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 376) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)).keys

theorem firstCell_keys (i j : Fin 376) (h : firstBase i ≤ firstBase j) :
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

theorem keys_eq (i j : Fin 376) (_h : i ≤ j) :
    gluingEither (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm)
      (keys i j) := by
  by_cases h : firstBase i ≤ firstBase j
  · simpa only [keys, routeAt, fastColumn_eq, ite_eq_left h] using firstCell_keys i j h
  · have hs := firstCell_keys j i (le_of_not_ge h)
    simpa only [keys, routeAt, fastColumn_eq, ite_eq_right h] using (gluingEither_swap _ _ _).mpr hs

end EN.Certificate.ReplayFlagActions.Block347
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block347 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block347

open EN.Certificate.ReplayGluingRows.Block347 (flagsSize)



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block347.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block347.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block347.keys (i.cast flagsSize)
    (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block347.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) := by
  have checked := EN.Certificate.ReplayFlagActions.Block347.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- Read the checked rational entry at indices of the block's flag list. -/
noncomputable def matrixAtFlags (i j : Fin block.flags.size) : ℚ :=
  EN.Certificate.ReplaySquareRows.Block347.matrixQ (i.cast flagsSize) (j.cast flagsSize)

theorem matrixAtFlags_eq (i j : Fin block.flags.size) :
    matrixAtFlags i j = replaySquareCoefficient block i.val j.val :=
  VerifiedFlagAction.matrixAtFlags_eq_of_size flagsSize
    EN.Certificate.ReplaySquareRows.Block347.matrixQ
    (replaySquareCoefficient block) EN.Certificate.ReplaySquareRows.Block347.matrixQ_eq i j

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
    replayBlockTerms ReplaySquareRows.Block347.matrixQ
      (reflectUpperKeys ReplayFlagActions.Block347.keys) :=
  VerifiedFlagAction.replayBlockTerms_cast flagsSize
    ReplaySquareRows.Block347.matrixQ
    ReplayFlagActions.Block347.keys

theorem termSlice_numeric (start count : ℕ) (h : start + count ≤ 376) :
    termSlice start count (flagsSize.symm ▸ h) =
      replayBlockTermsSlice ReplaySquareRows.Block347.matrixQ (reflectUpperKeys
        ReplayFlagActions.Block347.keys) start count h :=
  VerifiedFlagAction.replayBlockTermsSlice_cast flagsSize
    ReplaySquareRows.Block347.matrixQ
    ReplayFlagActions.Block347.keys start count h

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


end EN.Certificate.ReplayVerifiedBlock.Block347
end
end
