/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block332.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block332.Routes000
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitPairRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block332Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block332.PageCoordinates

/-! Check gluing witnesses and assemble the verified table for block 332. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block332.Rows -/
section

/- EN.Certificate.ReplayFlagActions.Block332.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block332



open EN.Certificate.ReplayGluingRows.Block332 VerifiedFlagAction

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
theorem RouteRow001Valid (j : Fin 302) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 1, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 301 := @Nat.sub_lt_sub_right j.val 302 1 h j.isLt
  let k : Fin 301 := ⟨j.val - 1, hj⟩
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
theorem RouteRow008Valid (j : Fin 302) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 8, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 294 := @Nat.sub_lt_sub_right j.val 302 8 h j.isLt
  let k : Fin 294 := ⟨j.val - 8, hj⟩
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
theorem RouteRow009Valid (j : Fin 302) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 9, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 9 < 293 := @Nat.sub_lt_sub_right j.val 302 9 h j.isLt
  let k : Fin 293 := ⟨j.val - 9, hj⟩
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
theorem RouteRow040Valid (j : Fin 302) (h : 40 ≤ j.val) :
    let route := (RouteRow040[j.val - 40]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 40, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 40 < 262 := @Nat.sub_lt_sub_right j.val 302 40 h j.isLt
  let k : Fin 262 := ⟨j.val - 40, hj⟩
  have he : 40 + (j.val - 40) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow040OK k
  unfold RouteRow040Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow040[j.val - 40]?.getD default)
    (packedImage 1 RouteRow040Reversals (j.val - 40) == 1)
    (blockIndex 40, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 40 (by decide)] using hk)
theorem RouteRow041Valid (j : Fin 302) (h : 41 ≤ j.val) :
    let route := (RouteRow041[j.val - 41]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 41, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 41 < 261 := @Nat.sub_lt_sub_right j.val 302 41 h j.isLt
  let k : Fin 261 := ⟨j.val - 41, hj⟩
  have he : 41 + (j.val - 41) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow041OK k
  unfold RouteRow041Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow041[j.val - 41]?.getD default)
    (packedImage 1 RouteRow041Reversals (j.val - 41) == 1)
    (blockIndex 41, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 41 (by decide)] using hk)
theorem RouteRow042Valid (j : Fin 302) (h : 42 ≤ j.val) :
    let route := (RouteRow042[j.val - 42]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 42, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 42 < 260 := @Nat.sub_lt_sub_right j.val 302 42 h j.isLt
  let k : Fin 260 := ⟨j.val - 42, hj⟩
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
theorem RouteRow043Valid (j : Fin 302) (h : 43 ≤ j.val) :
    let route := (RouteRow043[j.val - 43]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 43, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 43 < 259 := @Nat.sub_lt_sub_right j.val 302 43 h j.isLt
  let k : Fin 259 := ⟨j.val - 43, hj⟩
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
theorem RouteRow044Valid (j : Fin 302) (h : 44 ≤ j.val) :
    let route := (RouteRow044[j.val - 44]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 44, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 44 < 258 := @Nat.sub_lt_sub_right j.val 302 44 h j.isLt
  let k : Fin 258 := ⟨j.val - 44, hj⟩
  have he : 44 + (j.val - 44) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow044OK k
  unfold RouteRow044Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow044[j.val - 44]?.getD default)
    (packedImage 1 RouteRow044Reversals (j.val - 44) == 1)
    (blockIndex 44, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 44 (by decide)] using hk)
theorem RouteRow045Valid (j : Fin 302) (h : 45 ≤ j.val) :
    let route := (RouteRow045[j.val - 45]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 45, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 45 < 257 := @Nat.sub_lt_sub_right j.val 302 45 h j.isLt
  let k : Fin 257 := ⟨j.val - 45, hj⟩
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
theorem RouteRow046Valid (j : Fin 302) (h : 46 ≤ j.val) :
    let route := (RouteRow046[j.val - 46]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 46, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 46 < 256 := @Nat.sub_lt_sub_right j.val 302 46 h j.isLt
  let k : Fin 256 := ⟨j.val - 46, hj⟩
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
theorem RouteRow047Valid (j : Fin 302) (h : 47 ≤ j.val) :
    let route := (RouteRow047[j.val - 47]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 47, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 47 < 255 := @Nat.sub_lt_sub_right j.val 302 47 h j.isLt
  let k : Fin 255 := ⟨j.val - 47, hj⟩
  have he : 47 + (j.val - 47) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow047OK k
  unfold RouteRow047Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow047[j.val - 47]?.getD default)
    (packedImage 1 RouteRow047Reversals (j.val - 47) == 1)
    (blockIndex 47, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 47 (by decide)] using hk)
theorem RouteRow048Valid (j : Fin 302) (h : 48 ≤ j.val) :
    let route := (RouteRow048[j.val - 48]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 48, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 48 < 254 := @Nat.sub_lt_sub_right j.val 302 48 h j.isLt
  let k : Fin 254 := ⟨j.val - 48, hj⟩
  have he : 48 + (j.val - 48) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow048OK k
  unfold RouteRow048Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow048[j.val - 48]?.getD default)
    (packedImage 1 RouteRow048Reversals (j.val - 48) == 1)
    (blockIndex 48, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 48 (by decide)] using hk)
theorem RouteRow049Valid (j : Fin 302) (h : 49 ≤ j.val) :
    let route := (RouteRow049[j.val - 49]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 49, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 49 < 253 := @Nat.sub_lt_sub_right j.val 302 49 h j.isLt
  let k : Fin 253 := ⟨j.val - 49, hj⟩
  have he : 49 + (j.val - 49) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow049OK k
  unfold RouteRow049Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow049[j.val - 49]?.getD default)
    (packedImage 1 RouteRow049Reversals (j.val - 49) == 1)
    (blockIndex 49, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 49 (by decide)] using hk)
theorem RouteRow050Valid (j : Fin 302) (h : 50 ≤ j.val) :
    let route := (RouteRow050[j.val - 50]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 50, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 50 < 252 := @Nat.sub_lt_sub_right j.val 302 50 h j.isLt
  let k : Fin 252 := ⟨j.val - 50, hj⟩
  have he : 50 + (j.val - 50) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow050OK k
  unfold RouteRow050Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow050[j.val - 50]?.getD default)
    (packedImage 1 RouteRow050Reversals (j.val - 50) == 1)
    (blockIndex 50, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 50 (by decide)] using hk)
theorem RouteRow051Valid (j : Fin 302) (h : 51 ≤ j.val) :
    let route := (RouteRow051[j.val - 51]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 51, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 51 < 251 := @Nat.sub_lt_sub_right j.val 302 51 h j.isLt
  let k : Fin 251 := ⟨j.val - 51, hj⟩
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
theorem RouteRow052Valid (j : Fin 302) (h : 52 ≤ j.val) :
    let route := (RouteRow052[j.val - 52]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 52, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 52 < 250 := @Nat.sub_lt_sub_right j.val 302 52 h j.isLt
  let k : Fin 250 := ⟨j.val - 52, hj⟩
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
theorem RouteRow053Valid (j : Fin 302) (h : 53 ≤ j.val) :
    let route := (RouteRow053[j.val - 53]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 53, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 53 < 249 := @Nat.sub_lt_sub_right j.val 302 53 h j.isLt
  let k : Fin 249 := ⟨j.val - 53, hj⟩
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
theorem RouteRow054Valid (j : Fin 302) (h : 54 ≤ j.val) :
    let route := (RouteRow054[j.val - 54]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 54, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 54 < 248 := @Nat.sub_lt_sub_right j.val 302 54 h j.isLt
  let k : Fin 248 := ⟨j.val - 54, hj⟩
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
theorem RouteRow055Valid (j : Fin 302) (h : 55 ≤ j.val) :
    let route := (RouteRow055[j.val - 55]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 55, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 55 < 247 := @Nat.sub_lt_sub_right j.val 302 55 h j.isLt
  let k : Fin 247 := ⟨j.val - 55, hj⟩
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
theorem RouteRow056Valid (j : Fin 302) (h : 56 ≤ j.val) :
    let route := (RouteRow056[j.val - 56]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 56, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 56 < 246 := @Nat.sub_lt_sub_right j.val 302 56 h j.isLt
  let k : Fin 246 := ⟨j.val - 56, hj⟩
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
theorem RouteRow057Valid (j : Fin 302) (h : 57 ≤ j.val) :
    let route := (RouteRow057[j.val - 57]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 57, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 57 < 245 := @Nat.sub_lt_sub_right j.val 302 57 h j.isLt
  let k : Fin 245 := ⟨j.val - 57, hj⟩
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
theorem RouteRow058Valid (j : Fin 302) (h : 58 ≤ j.val) :
    let route := (RouteRow058[j.val - 58]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 58, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 58 < 244 := @Nat.sub_lt_sub_right j.val 302 58 h j.isLt
  let k : Fin 244 := ⟨j.val - 58, hj⟩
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
theorem RouteRow059Valid (j : Fin 302) (h : 59 ≤ j.val) :
    let route := (RouteRow059[j.val - 59]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 59, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 59 < 243 := @Nat.sub_lt_sub_right j.val 302 59 h j.isLt
  let k : Fin 243 := ⟨j.val - 59, hj⟩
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
theorem RouteRow060Valid (j : Fin 302) (h : 60 ≤ j.val) :
    let route := (RouteRow060[j.val - 60]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 60, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 60 < 242 := @Nat.sub_lt_sub_right j.val 302 60 h j.isLt
  let k : Fin 242 := ⟨j.val - 60, hj⟩
  have he : 60 + (j.val - 60) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow060OK k
  unfold RouteRow060Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow060[j.val - 60]?.getD default)
    (packedImage 1 RouteRow060Reversals (j.val - 60) == 1)
    (blockIndex 60, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 60 (by decide)] using hk)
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
theorem RouteRow062Valid (j : Fin 302) (h : 62 ≤ j.val) :
    let route := (RouteRow062[j.val - 62]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 62, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 62 < 240 := @Nat.sub_lt_sub_right j.val 302 62 h j.isLt
  let k : Fin 240 := ⟨j.val - 62, hj⟩
  have he : 62 + (j.val - 62) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow062OK k
  unfold RouteRow062Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow062[j.val - 62]?.getD default)
    (packedImage 1 RouteRow062Reversals (j.val - 62) == 1)
    (blockIndex 62, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 62 (by decide)] using hk)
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
theorem RouteRow067Valid (j : Fin 302) (h : 67 ≤ j.val) :
    let route := (RouteRow067[j.val - 67]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 67, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 67 < 235 := @Nat.sub_lt_sub_right j.val 302 67 h j.isLt
  let k : Fin 235 := ⟨j.val - 67, hj⟩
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
theorem RouteRow068Valid (j : Fin 302) (h : 68 ≤ j.val) :
    let route := (RouteRow068[j.val - 68]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 68, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 68 < 234 := @Nat.sub_lt_sub_right j.val 302 68 h j.isLt
  let k : Fin 234 := ⟨j.val - 68, hj⟩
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
theorem RouteRow070Valid (j : Fin 302) (h : 70 ≤ j.val) :
    let route := (RouteRow070[j.val - 70]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 70, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 70 < 232 := @Nat.sub_lt_sub_right j.val 302 70 h j.isLt
  let k : Fin 232 := ⟨j.val - 70, hj⟩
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
theorem RouteRow076Valid (j : Fin 302) (h : 76 ≤ j.val) :
    let route := (RouteRow076[j.val - 76]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 76, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 76 < 226 := @Nat.sub_lt_sub_right j.val 302 76 h j.isLt
  let k : Fin 226 := ⟨j.val - 76, hj⟩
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
theorem RouteRow077Valid (j : Fin 302) (h : 77 ≤ j.val) :
    let route := (RouteRow077[j.val - 77]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 77, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 77 < 225 := @Nat.sub_lt_sub_right j.val 302 77 h j.isLt
  let k : Fin 225 := ⟨j.val - 77, hj⟩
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
theorem RouteRow116Valid (j : Fin 302) (h : 116 ≤ j.val) :
    let route := (RouteRow116[j.val - 116]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 116, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 116 < 186 := @Nat.sub_lt_sub_right j.val 302 116 h j.isLt
  let k : Fin 186 := ⟨j.val - 116, hj⟩
  have he : 116 + (j.val - 116) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow116OK k
  unfold RouteRow116Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow116[j.val - 116]?.getD default)
    (packedImage 1 RouteRow116Reversals (j.val - 116) == 1)
    (blockIndex 116, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 116 (by decide)] using hk)
theorem RouteRow117Valid (j : Fin 302) (h : 117 ≤ j.val) :
    let route := (RouteRow117[j.val - 117]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 117, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 117 < 185 := @Nat.sub_lt_sub_right j.val 302 117 h j.isLt
  let k : Fin 185 := ⟨j.val - 117, hj⟩
  have he : 117 + (j.val - 117) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow117OK k
  unfold RouteRow117Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow117[j.val - 117]?.getD default)
    (packedImage 1 RouteRow117Reversals (j.val - 117) == 1)
    (blockIndex 117, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 117 (by decide)] using hk)
theorem RouteRow119Valid (j : Fin 302) (h : 119 ≤ j.val) :
    let route := (RouteRow119[j.val - 119]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 119, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 119 < 183 := @Nat.sub_lt_sub_right j.val 302 119 h j.isLt
  let k : Fin 183 := ⟨j.val - 119, hj⟩
  have he : 119 + (j.val - 119) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow119OK k
  unfold RouteRow119Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow119[j.val - 119]?.getD default)
    (packedImage 1 RouteRow119Reversals (j.val - 119) == 1)
    (blockIndex 119, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 119 (by decide)] using hk)
theorem RouteRow120Valid (j : Fin 302) (h : 120 ≤ j.val) :
    let route := (RouteRow120[j.val - 120]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 120, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 120 < 182 := @Nat.sub_lt_sub_right j.val 302 120 h j.isLt
  let k : Fin 182 := ⟨j.val - 120, hj⟩
  have he : 120 + (j.val - 120) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow120OK k
  unfold RouteRow120Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow120[j.val - 120]?.getD default)
    (packedImage 1 RouteRow120Reversals (j.val - 120) == 1)
    (blockIndex 120, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 120 (by decide)] using hk)
theorem RouteRow122Valid (j : Fin 302) (h : 122 ≤ j.val) :
    let route := (RouteRow122[j.val - 122]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 122, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 122 < 180 := @Nat.sub_lt_sub_right j.val 302 122 h j.isLt
  let k : Fin 180 := ⟨j.val - 122, hj⟩
  have he : 122 + (j.val - 122) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow122OK k
  unfold RouteRow122Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow122[j.val - 122]?.getD default)
    (packedImage 1 RouteRow122Reversals (j.val - 122) == 1)
    (blockIndex 122, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 122 (by decide)] using hk)
theorem RouteRow124Valid (j : Fin 302) (h : 124 ≤ j.val) :
    let route := (RouteRow124[j.val - 124]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 124, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 124 < 178 := @Nat.sub_lt_sub_right j.val 302 124 h j.isLt
  let k : Fin 178 := ⟨j.val - 124, hj⟩
  have he : 124 + (j.val - 124) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow124OK k
  unfold RouteRow124Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow124[j.val - 124]?.getD default)
    (packedImage 1 RouteRow124Reversals (j.val - 124) == 1)
    (blockIndex 124, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 124 (by decide)] using hk)
theorem RouteRow125Valid (j : Fin 302) (h : 125 ≤ j.val) :
    let route := (RouteRow125[j.val - 125]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 125, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 125 < 177 := @Nat.sub_lt_sub_right j.val 302 125 h j.isLt
  let k : Fin 177 := ⟨j.val - 125, hj⟩
  have he : 125 + (j.val - 125) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow125OK k
  unfold RouteRow125Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow125[j.val - 125]?.getD default)
    (packedImage 1 RouteRow125Reversals (j.val - 125) == 1)
    (blockIndex 125, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 125 (by decide)] using hk)
theorem RouteRow127Valid (j : Fin 302) (h : 127 ≤ j.val) :
    let route := (RouteRow127[j.val - 127]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 127, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 127 < 175 := @Nat.sub_lt_sub_right j.val 302 127 h j.isLt
  let k : Fin 175 := ⟨j.val - 127, hj⟩
  have he : 127 + (j.val - 127) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow127OK k
  unfold RouteRow127Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow127[j.val - 127]?.getD default)
    (packedImage 1 RouteRow127Reversals (j.val - 127) == 1)
    (blockIndex 127, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 127 (by decide)] using hk)
theorem RouteRow128Valid (j : Fin 302) (h : 128 ≤ j.val) :
    let route := (RouteRow128[j.val - 128]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 128, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 128 < 174 := @Nat.sub_lt_sub_right j.val 302 128 h j.isLt
  let k : Fin 174 := ⟨j.val - 128, hj⟩
  have he : 128 + (j.val - 128) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow128OK k
  unfold RouteRow128Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow128[j.val - 128]?.getD default)
    (packedImage 1 RouteRow128Reversals (j.val - 128) == 1)
    (blockIndex 128, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 128 (by decide)] using hk)
theorem RouteRow129Valid (j : Fin 302) (h : 129 ≤ j.val) :
    let route := (RouteRow129[j.val - 129]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 129, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 129 < 173 := @Nat.sub_lt_sub_right j.val 302 129 h j.isLt
  let k : Fin 173 := ⟨j.val - 129, hj⟩
  have he : 129 + (j.val - 129) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow129OK k
  unfold RouteRow129Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow129[j.val - 129]?.getD default)
    (packedImage 1 RouteRow129Reversals (j.val - 129) == 1)
    (blockIndex 129, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 129 (by decide)] using hk)
theorem RouteRow131Valid (j : Fin 302) (h : 131 ≤ j.val) :
    let route := (RouteRow131[j.val - 131]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 131, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 131 < 171 := @Nat.sub_lt_sub_right j.val 302 131 h j.isLt
  let k : Fin 171 := ⟨j.val - 131, hj⟩
  have he : 131 + (j.val - 131) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow131OK k
  unfold RouteRow131Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow131[j.val - 131]?.getD default)
    (packedImage 1 RouteRow131Reversals (j.val - 131) == 1)
    (blockIndex 131, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 131 (by decide)] using hk)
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
theorem RouteRow134Valid (j : Fin 302) (h : 134 ≤ j.val) :
    let route := (RouteRow134[j.val - 134]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 134, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 134 < 168 := @Nat.sub_lt_sub_right j.val 302 134 h j.isLt
  let k : Fin 168 := ⟨j.val - 134, hj⟩
  have he : 134 + (j.val - 134) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow134OK k
  unfold RouteRow134Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow134[j.val - 134]?.getD default)
    (packedImage 1 RouteRow134Reversals (j.val - 134) == 1)
    (blockIndex 134, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 134 (by decide)] using hk)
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
theorem RouteRow139Valid (j : Fin 302) (h : 139 ≤ j.val) :
    let route := (RouteRow139[j.val - 139]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 139, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 139 < 163 := @Nat.sub_lt_sub_right j.val 302 139 h j.isLt
  let k : Fin 163 := ⟨j.val - 139, hj⟩
  have he : 139 + (j.val - 139) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow139OK k
  unfold RouteRow139Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow139[j.val - 139]?.getD default)
    (packedImage 1 RouteRow139Reversals (j.val - 139) == 1)
    (blockIndex 139, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 139 (by decide)] using hk)
theorem RouteRow140Valid (j : Fin 302) (h : 140 ≤ j.val) :
    let route := (RouteRow140[j.val - 140]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 140, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 140 < 162 := @Nat.sub_lt_sub_right j.val 302 140 h j.isLt
  let k : Fin 162 := ⟨j.val - 140, hj⟩
  have he : 140 + (j.val - 140) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow140OK k
  unfold RouteRow140Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow140[j.val - 140]?.getD default)
    (packedImage 1 RouteRow140Reversals (j.val - 140) == 1)
    (blockIndex 140, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 140 (by decide)] using hk)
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
theorem RouteRow143Valid (j : Fin 302) (h : 143 ≤ j.val) :
    let route := (RouteRow143[j.val - 143]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 143, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 143 < 159 := @Nat.sub_lt_sub_right j.val 302 143 h j.isLt
  let k : Fin 159 := ⟨j.val - 143, hj⟩
  have he : 143 + (j.val - 143) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow143OK k
  unfold RouteRow143Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow143[j.val - 143]?.getD default)
    (packedImage 1 RouteRow143Reversals (j.val - 143) == 1)
    (blockIndex 143, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 143 (by decide)] using hk)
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
theorem RouteRow149Valid (j : Fin 302) (h : 149 ≤ j.val) :
    let route := (RouteRow149[j.val - 149]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 149, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 149 < 153 := @Nat.sub_lt_sub_right j.val 302 149 h j.isLt
  let k : Fin 153 := ⟨j.val - 149, hj⟩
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
theorem RouteRow150Valid (j : Fin 302) (h : 150 ≤ j.val) :
    let route := (RouteRow150[j.val - 150]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 150, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 150 < 152 := @Nat.sub_lt_sub_right j.val 302 150 h j.isLt
  let k : Fin 152 := ⟨j.val - 150, hj⟩
  have he : 150 + (j.val - 150) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow150OK k
  unfold RouteRow150Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow150[j.val - 150]?.getD default)
    (packedImage 1 RouteRow150Reversals (j.val - 150) == 1)
    (blockIndex 150, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 150 (by decide)] using hk)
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
theorem RouteRow154Valid (j : Fin 302) (h : 154 ≤ j.val) :
    let route := (RouteRow154[j.val - 154]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 154, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 154 < 148 := @Nat.sub_lt_sub_right j.val 302 154 h j.isLt
  let k : Fin 148 := ⟨j.val - 154, hj⟩
  have he : 154 + (j.val - 154) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow154OK k
  unfold RouteRow154Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow154[j.val - 154]?.getD default)
    (packedImage 1 RouteRow154Reversals (j.val - 154) == 1)
    (blockIndex 154, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 154 (by decide)] using hk)
theorem RouteRow155Valid (j : Fin 302) (h : 155 ≤ j.val) :
    let route := (RouteRow155[j.val - 155]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 155, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 155 < 147 := @Nat.sub_lt_sub_right j.val 302 155 h j.isLt
  let k : Fin 147 := ⟨j.val - 155, hj⟩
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
theorem RouteRow166Valid (j : Fin 302) (h : 166 ≤ j.val) :
    let route := (RouteRow166[j.val - 166]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 166, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 166 < 136 := @Nat.sub_lt_sub_right j.val 302 166 h j.isLt
  let k : Fin 136 := ⟨j.val - 166, hj⟩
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
theorem RouteRow190Valid (j : Fin 302) (h : 190 ≤ j.val) :
    let route := (RouteRow190[j.val - 190]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 190, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 190 < 112 := @Nat.sub_lt_sub_right j.val 302 190 h j.isLt
  let k : Fin 112 := ⟨j.val - 190, hj⟩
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
theorem RouteRow191Valid (j : Fin 302) (h : 191 ≤ j.val) :
    let route := (RouteRow191[j.val - 191]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 191, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 191 < 111 := @Nat.sub_lt_sub_right j.val 302 191 h j.isLt
  let k : Fin 111 := ⟨j.val - 191, hj⟩
  have he : 191 + (j.val - 191) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow191OK k
  unfold RouteRow191Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow191[j.val - 191]?.getD default)
    (packedImage 1 RouteRow191Reversals (j.val - 191) == 1)
    (blockIndex 191, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 191 (by decide)] using hk)
theorem RouteRow192Valid (j : Fin 302) (h : 192 ≤ j.val) :
    let route := (RouteRow192[j.val - 192]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 192, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 192 < 110 := @Nat.sub_lt_sub_right j.val 302 192 h j.isLt
  let k : Fin 110 := ⟨j.val - 192, hj⟩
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
theorem RouteRow193Valid (j : Fin 302) (h : 193 ≤ j.val) :
    let route := (RouteRow193[j.val - 193]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 193, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 193 < 109 := @Nat.sub_lt_sub_right j.val 302 193 h j.isLt
  let k : Fin 109 := ⟨j.val - 193, hj⟩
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
theorem RouteRow194Valid (j : Fin 302) (h : 194 ≤ j.val) :
    let route := (RouteRow194[j.val - 194]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 194, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 194 < 108 := @Nat.sub_lt_sub_right j.val 302 194 h j.isLt
  let k : Fin 108 := ⟨j.val - 194, hj⟩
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
theorem RouteRow195Valid (j : Fin 302) (h : 195 ≤ j.val) :
    let route := (RouteRow195[j.val - 195]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 195, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 195 < 107 := @Nat.sub_lt_sub_right j.val 302 195 h j.isLt
  let k : Fin 107 := ⟨j.val - 195, hj⟩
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
theorem RouteRow196Valid (j : Fin 302) (h : 196 ≤ j.val) :
    let route := (RouteRow196[j.val - 196]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 196, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 196 < 106 := @Nat.sub_lt_sub_right j.val 302 196 h j.isLt
  let k : Fin 106 := ⟨j.val - 196, hj⟩
  have he : 196 + (j.val - 196) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow196OK k
  unfold RouteRow196Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow196[j.val - 196]?.getD default)
    (packedImage 1 RouteRow196Reversals (j.val - 196) == 1)
    (blockIndex 196, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 196 (by decide)] using hk)
theorem RouteRow197Valid (j : Fin 302) (h : 197 ≤ j.val) :
    let route := (RouteRow197[j.val - 197]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 197, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 197 < 105 := @Nat.sub_lt_sub_right j.val 302 197 h j.isLt
  let k : Fin 105 := ⟨j.val - 197, hj⟩
  have he : 197 + (j.val - 197) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow197OK k
  unfold RouteRow197Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow197[j.val - 197]?.getD default)
    (packedImage 1 RouteRow197Reversals (j.val - 197) == 1)
    (blockIndex 197, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 197 (by decide)] using hk)
theorem RouteRow198Valid (j : Fin 302) (h : 198 ≤ j.val) :
    let route := (RouteRow198[j.val - 198]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 198, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 198 < 104 := @Nat.sub_lt_sub_right j.val 302 198 h j.isLt
  let k : Fin 104 := ⟨j.val - 198, hj⟩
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
theorem RouteRow199Valid (j : Fin 302) (h : 199 ≤ j.val) :
    let route := (RouteRow199[j.val - 199]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 199, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 199 < 103 := @Nat.sub_lt_sub_right j.val 302 199 h j.isLt
  let k : Fin 103 := ⟨j.val - 199, hj⟩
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
theorem RouteRow200Valid (j : Fin 302) (h : 200 ≤ j.val) :
    let route := (RouteRow200[j.val - 200]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 200, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 200 < 102 := @Nat.sub_lt_sub_right j.val 302 200 h j.isLt
  let k : Fin 102 := ⟨j.val - 200, hj⟩
  have he : 200 + (j.val - 200) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow200OK k
  unfold RouteRow200Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow200[j.val - 200]?.getD default)
    (packedImage 1 RouteRow200Reversals (j.val - 200) == 1)
    (blockIndex 200, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 200 (by decide)] using hk)
theorem RouteRow201Valid (j : Fin 302) (h : 201 ≤ j.val) :
    let route := (RouteRow201[j.val - 201]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 201, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 201 < 101 := @Nat.sub_lt_sub_right j.val 302 201 h j.isLt
  let k : Fin 101 := ⟨j.val - 201, hj⟩
  have he : 201 + (j.val - 201) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow201OK k
  unfold RouteRow201Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow201[j.val - 201]?.getD default)
    (packedImage 1 RouteRow201Reversals (j.val - 201) == 1)
    (blockIndex 201, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 201 (by decide)] using hk)
theorem RouteRow202Valid (j : Fin 302) (h : 202 ≤ j.val) :
    let route := (RouteRow202[j.val - 202]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 202, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 202 < 100 := @Nat.sub_lt_sub_right j.val 302 202 h j.isLt
  let k : Fin 100 := ⟨j.val - 202, hj⟩
  have he : 202 + (j.val - 202) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow202OK k
  unfold RouteRow202Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow202[j.val - 202]?.getD default)
    (packedImage 1 RouteRow202Reversals (j.val - 202) == 1)
    (blockIndex 202, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 202 (by decide)] using hk)
theorem RouteRow203Valid (j : Fin 302) (h : 203 ≤ j.val) :
    let route := (RouteRow203[j.val - 203]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 203, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 203 < 99 := @Nat.sub_lt_sub_right j.val 302 203 h j.isLt
  let k : Fin 99 := ⟨j.val - 203, hj⟩
  have he : 203 + (j.val - 203) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow203OK k
  unfold RouteRow203Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow203[j.val - 203]?.getD default)
    (packedImage 1 RouteRow203Reversals (j.val - 203) == 1)
    (blockIndex 203, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 203 (by decide)] using hk)
theorem RouteRow204Valid (j : Fin 302) (h : 204 ≤ j.val) :
    let route := (RouteRow204[j.val - 204]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 204, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 204 < 98 := @Nat.sub_lt_sub_right j.val 302 204 h j.isLt
  let k : Fin 98 := ⟨j.val - 204, hj⟩
  have he : 204 + (j.val - 204) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow204OK k
  unfold RouteRow204Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow204[j.val - 204]?.getD default)
    (packedImage 1 RouteRow204Reversals (j.val - 204) == 1)
    (blockIndex 204, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 204 (by decide)] using hk)
theorem RouteRow205Valid (j : Fin 302) (h : 205 ≤ j.val) :
    let route := (RouteRow205[j.val - 205]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 205, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 205 < 97 := @Nat.sub_lt_sub_right j.val 302 205 h j.isLt
  let k : Fin 97 := ⟨j.val - 205, hj⟩
  have he : 205 + (j.val - 205) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow205OK k
  unfold RouteRow205Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow205[j.val - 205]?.getD default)
    (packedImage 1 RouteRow205Reversals (j.val - 205) == 1)
    (blockIndex 205, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 205 (by decide)] using hk)
theorem RouteRow206Valid (j : Fin 302) (h : 206 ≤ j.val) :
    let route := (RouteRow206[j.val - 206]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 206, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 206 < 96 := @Nat.sub_lt_sub_right j.val 302 206 h j.isLt
  let k : Fin 96 := ⟨j.val - 206, hj⟩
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
theorem RouteRow208Valid (j : Fin 302) (h : 208 ≤ j.val) :
    let route := (RouteRow208[j.val - 208]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 208, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 208 < 94 := @Nat.sub_lt_sub_right j.val 302 208 h j.isLt
  let k : Fin 94 := ⟨j.val - 208, hj⟩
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
theorem RouteRow213Valid (j : Fin 302) (h : 213 ≤ j.val) :
    let route := (RouteRow213[j.val - 213]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 213, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 213 < 89 := @Nat.sub_lt_sub_right j.val 302 213 h j.isLt
  let k : Fin 89 := ⟨j.val - 213, hj⟩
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
theorem RouteRow214Valid (j : Fin 302) (h : 214 ≤ j.val) :
    let route := (RouteRow214[j.val - 214]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 214, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 214 < 88 := @Nat.sub_lt_sub_right j.val 302 214 h j.isLt
  let k : Fin 88 := ⟨j.val - 214, hj⟩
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
theorem RouteRow217Valid (j : Fin 302) (h : 217 ≤ j.val) :
    let route := (RouteRow217[j.val - 217]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 217, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 217 < 85 := @Nat.sub_lt_sub_right j.val 302 217 h j.isLt
  let k : Fin 85 := ⟨j.val - 217, hj⟩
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
theorem RouteRow223Valid (j : Fin 302) (h : 223 ≤ j.val) :
    let route := (RouteRow223[j.val - 223]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 223, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 223 < 79 := @Nat.sub_lt_sub_right j.val 302 223 h j.isLt
  let k : Fin 79 := ⟨j.val - 223, hj⟩
  have he : 223 + (j.val - 223) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow223OK k
  unfold RouteRow223Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow223[j.val - 223]?.getD default)
    (packedImage 1 RouteRow223Reversals (j.val - 223) == 1)
    (blockIndex 223, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 223 (by decide)] using hk)
theorem RouteRow224Valid (j : Fin 302) (h : 224 ≤ j.val) :
    let route := (RouteRow224[j.val - 224]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 224, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 224 < 78 := @Nat.sub_lt_sub_right j.val 302 224 h j.isLt
  let k : Fin 78 := ⟨j.val - 224, hj⟩
  have he : 224 + (j.val - 224) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow224OK k
  unfold RouteRow224Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow224[j.val - 224]?.getD default)
    (packedImage 1 RouteRow224Reversals (j.val - 224) == 1)
    (blockIndex 224, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 224 (by decide)] using hk)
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
theorem RouteRow262Valid (j : Fin 302) (h : 262 ≤ j.val) :
    let route := (RouteRow262[j.val - 262]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 262, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 262 < 40 := @Nat.sub_lt_sub_right j.val 302 262 h j.isLt
  let k : Fin 40 := ⟨j.val - 262, hj⟩
  have he : 262 + (j.val - 262) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow262OK k
  unfold RouteRow262Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow262[j.val - 262]?.getD default)
    (packedImage 1 RouteRow262Reversals (j.val - 262) == 1)
    (blockIndex 262, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 262 (by decide)] using hk)
theorem RouteRow263Valid (j : Fin 302) (h : 263 ≤ j.val) :
    let route := (RouteRow263[j.val - 263]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 263, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 263 < 39 := @Nat.sub_lt_sub_right j.val 302 263 h j.isLt
  let k : Fin 39 := ⟨j.val - 263, hj⟩
  have he : 263 + (j.val - 263) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow263OK k
  unfold RouteRow263Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow263[j.val - 263]?.getD default)
    (packedImage 1 RouteRow263Reversals (j.val - 263) == 1)
    (blockIndex 263, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 263 (by decide)] using hk)
theorem RouteRow265Valid (j : Fin 302) (h : 265 ≤ j.val) :
    let route := (RouteRow265[j.val - 265]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 265, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 265 < 37 := @Nat.sub_lt_sub_right j.val 302 265 h j.isLt
  let k : Fin 37 := ⟨j.val - 265, hj⟩
  have he : 265 + (j.val - 265) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow265OK k
  unfold RouteRow265Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow265[j.val - 265]?.getD default)
    (packedImage 1 RouteRow265Reversals (j.val - 265) == 1)
    (blockIndex 265, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 265 (by decide)] using hk)
theorem RouteRow266Valid (j : Fin 302) (h : 266 ≤ j.val) :
    let route := (RouteRow266[j.val - 266]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 266, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 266 < 36 := @Nat.sub_lt_sub_right j.val 302 266 h j.isLt
  let k : Fin 36 := ⟨j.val - 266, hj⟩
  have he : 266 + (j.val - 266) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow266OK k
  unfold RouteRow266Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow266[j.val - 266]?.getD default)
    (packedImage 1 RouteRow266Reversals (j.val - 266) == 1)
    (blockIndex 266, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 266 (by decide)] using hk)
theorem RouteRow268Valid (j : Fin 302) (h : 268 ≤ j.val) :
    let route := (RouteRow268[j.val - 268]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 268, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 268 < 34 := @Nat.sub_lt_sub_right j.val 302 268 h j.isLt
  let k : Fin 34 := ⟨j.val - 268, hj⟩
  have he : 268 + (j.val - 268) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow268OK k
  unfold RouteRow268Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow268[j.val - 268]?.getD default)
    (packedImage 1 RouteRow268Reversals (j.val - 268) == 1)
    (blockIndex 268, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 268 (by decide)] using hk)
theorem RouteRow270Valid (j : Fin 302) (h : 270 ≤ j.val) :
    let route := (RouteRow270[j.val - 270]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 270, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 270 < 32 := @Nat.sub_lt_sub_right j.val 302 270 h j.isLt
  let k : Fin 32 := ⟨j.val - 270, hj⟩
  have he : 270 + (j.val - 270) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow270OK k
  unfold RouteRow270Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow270[j.val - 270]?.getD default)
    (packedImage 1 RouteRow270Reversals (j.val - 270) == 1)
    (blockIndex 270, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 270 (by decide)] using hk)
theorem RouteRow271Valid (j : Fin 302) (h : 271 ≤ j.val) :
    let route := (RouteRow271[j.val - 271]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 271, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 271 < 31 := @Nat.sub_lt_sub_right j.val 302 271 h j.isLt
  let k : Fin 31 := ⟨j.val - 271, hj⟩
  have he : 271 + (j.val - 271) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow271OK k
  unfold RouteRow271Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow271[j.val - 271]?.getD default)
    (packedImage 1 RouteRow271Reversals (j.val - 271) == 1)
    (blockIndex 271, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 271 (by decide)] using hk)
theorem RouteRow272Valid (j : Fin 302) (h : 272 ≤ j.val) :
    let route := (RouteRow272[j.val - 272]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 272, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 272 < 30 := @Nat.sub_lt_sub_right j.val 302 272 h j.isLt
  let k : Fin 30 := ⟨j.val - 272, hj⟩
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
theorem RouteRow274Valid (j : Fin 302) (h : 274 ≤ j.val) :
    let route := (RouteRow274[j.val - 274]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 274, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 274 < 28 := @Nat.sub_lt_sub_right j.val 302 274 h j.isLt
  let k : Fin 28 := ⟨j.val - 274, hj⟩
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
theorem RouteRow275Valid (j : Fin 302) (h : 275 ≤ j.val) :
    let route := (RouteRow275[j.val - 275]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 275, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 275 < 27 := @Nat.sub_lt_sub_right j.val 302 275 h j.isLt
  let k : Fin 27 := ⟨j.val - 275, hj⟩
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
theorem RouteRow276Valid (j : Fin 302) (h : 276 ≤ j.val) :
    let route := (RouteRow276[j.val - 276]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 276, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 276 < 26 := @Nat.sub_lt_sub_right j.val 302 276 h j.isLt
  let k : Fin 26 := ⟨j.val - 276, hj⟩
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
theorem RouteRow278Valid (j : Fin 302) (h : 278 ≤ j.val) :
    let route := (RouteRow278[j.val - 278]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 278, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 278 < 24 := @Nat.sub_lt_sub_right j.val 302 278 h j.isLt
  let k : Fin 24 := ⟨j.val - 278, hj⟩
  have he : 278 + (j.val - 278) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow278OK k
  unfold RouteRow278Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow278[j.val - 278]?.getD default)
    (packedImage 1 RouteRow278Reversals (j.val - 278) == 1)
    (blockIndex 278, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 278 (by decide)] using hk)
theorem RouteRow280Valid (j : Fin 302) (h : 280 ≤ j.val) :
    let route := (RouteRow280[j.val - 280]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 280, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 280 < 22 := @Nat.sub_lt_sub_right j.val 302 280 h j.isLt
  let k : Fin 22 := ⟨j.val - 280, hj⟩
  have he : 280 + (j.val - 280) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow280OK k
  unfold RouteRow280Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow280[j.val - 280]?.getD default)
    (packedImage 1 RouteRow280Reversals (j.val - 280) == 1)
    (blockIndex 280, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 280 (by decide)] using hk)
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
theorem RouteRow282Valid (j : Fin 302) (h : 282 ≤ j.val) :
    let route := (RouteRow282[j.val - 282]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 282, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 282 < 20 := @Nat.sub_lt_sub_right j.val 302 282 h j.isLt
  let k : Fin 20 := ⟨j.val - 282, hj⟩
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
theorem RouteRow287Valid (j : Fin 302) (h : 287 ≤ j.val) :
    let route := (RouteRow287[j.val - 287]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 287, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 287 < 15 := @Nat.sub_lt_sub_right j.val 302 287 h j.isLt
  let k : Fin 15 := ⟨j.val - 287, hj⟩
  have he : 287 + (j.val - 287) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow287OK k
  unfold RouteRow287Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow287[j.val - 287]?.getD default)
    (packedImage 1 RouteRow287Reversals (j.val - 287) == 1)
    (blockIndex 287, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 287 (by decide)] using hk)
theorem RouteRow288Valid (j : Fin 302) (h : 288 ≤ j.val) :
    let route := (RouteRow288[j.val - 288]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 288, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 288 < 14 := @Nat.sub_lt_sub_right j.val 302 288 h j.isLt
  let k : Fin 14 := ⟨j.val - 288, hj⟩
  have he : 288 + (j.val - 288) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow288OK k
  unfold RouteRow288Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow288[j.val - 288]?.getD default)
    (packedImage 1 RouteRow288Reversals (j.val - 288) == 1)
    (blockIndex 288, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 288 (by decide)] using hk)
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
theorem RouteRow292Valid (j : Fin 302) (h : 292 ≤ j.val) :
    let route := (RouteRow292[j.val - 292]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 292, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 292 < 10 := @Nat.sub_lt_sub_right j.val 302 292 h j.isLt
  let k : Fin 10 := ⟨j.val - 292, hj⟩
  have he : 292 + (j.val - 292) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow292OK k
  unfold RouteRow292Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow292[j.val - 292]?.getD default)
    (packedImage 1 RouteRow292Reversals (j.val - 292) == 1)
    (blockIndex 292, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 292 (by decide)] using hk)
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
theorem RouteRow298Valid (j : Fin 302) (h : 298 ≤ j.val) :
    let route := (RouteRow298[j.val - 298]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 298, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 298 < 4 := @Nat.sub_lt_sub_right j.val 302 298 h j.isLt
  let k : Fin 4 := ⟨j.val - 298, hj⟩
  have he : 298 + (j.val - 298) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow298OK k
  unfold RouteRow298Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow298[j.val - 298]?.getD default)
    (packedImage 1 RouteRow298Reversals (j.val - 298) == 1)
    (blockIndex 298, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 298 (by decide)] using hk)
theorem RouteRow299Valid (j : Fin 302) (h : 299 ≤ j.val) :
    let route := (RouteRow299[j.val - 299]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 299, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 299 < 3 := @Nat.sub_lt_sub_right j.val 302 299 h j.isLt
  let k : Fin 3 := ⟨j.val - 299, hj⟩
  have he : 299 + (j.val - 299) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow299OK k
  unfold RouteRow299Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow299[j.val - 299]?.getD default)
    (packedImage 1 RouteRow299Reversals (j.val - 299) == 1)
    (blockIndex 299, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 299 (by decide)] using hk)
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
    then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (0, []) else (1, [])) else (if
    i.val < 3 then (1, [0]) else (2, []))) else (if i.val < 6 then (if i.val < 5 then (3, [])
    else (3, [0])) else (if i.val < 7 then (4, []) else (if i.val < 8 then (5, []) else (6, [
    ]))))) else (if i.val < 13 then (if i.val < 11 then (if i.val < 10 then (7, []) else (6, [0
    ])) else (if i.val < 12 then (7, [0]) else (8, []))) else (if i.val < 15 then (if i.val < 14
    then (9, []) else (10, [])) else (if i.val < 16 then (11, []) else (if i.val < 17 then (12,
    []) else (11, [0])))))) else (if i.val < 27 then (if i.val < 22 then (if i.val < 20 then (if
    i.val < 19 then (12, [0]) else (13, [])) else (if i.val < 21 then (14, []) else (15, [])))
    else (if i.val < 24 then (if i.val < 23 then (16, []) else (15, [0])) else (if i.val < 25
    then (16, [0]) else (if i.val < 26 then (17, []) else (18, []))))) else (if i.val < 32 then
    (if i.val < 29 then (if i.val < 28 then (19, []) else (20, [])) else (if i.val < 30 then
    (19, [0]) else (if i.val < 31 then (20, [0]) else (21, [])))) else (if i.val < 34 then (if
    i.val < 33 then (22, []) else (23, [])) else (if i.val < 35 then (23, [0]) else (if i.val <
    36 then (24, []) else (25, []))))))) else (if i.val < 56 then (if i.val < 46 then (if i.val
    < 41 then (if i.val < 39 then (if i.val < 38 then (26, []) else (26, [0])) else (if i.val <
    40 then (27, []) else (28, []))) else (if i.val < 43 then (if i.val < 42 then (29, []) else
    (30, [])) else (if i.val < 44 then (31, []) else (if i.val < 45 then (32, []) else (33, [
    ]))))) else (if i.val < 51 then (if i.val < 48 then (if i.val < 47 then (34, []) else (35, [
    ])) else (if i.val < 49 then (36, []) else (if i.val < 50 then (37, []) else (38, []))))
    else (if i.val < 53 then (if i.val < 52 then (39, []) else (40, [])) else (if i.val < 54
    then (41, []) else (if i.val < 55 then (42, []) else (43, [])))))) else (if i.val < 65 then
    (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then (44, []) else (45, [])) else (if
    i.val < 59 then (46, []) else (47, []))) else (if i.val < 62 then (if i.val < 61 then (48, [
    ]) else (49, [])) else (if i.val < 63 then (50, []) else (if i.val < 64 then (51, []) else
    (52, []))))) else (if i.val < 70 then (if i.val < 67 then (if i.val < 66 then (53, []) else
    (54, [])) else (if i.val < 68 then (55, []) else (if i.val < 69 then (56, []) else (57, [
    ])))) else (if i.val < 72 then (if i.val < 71 then (58, []) else (59, [])) else (if i.val <
    73 then (60, []) else (if i.val < 74 then (61, []) else (62, [])))))))) else (if i.val < 113
    then (if i.val < 94 then (if i.val < 84 then (if i.val < 79 then (if i.val < 77 then (if
    i.val < 76 then (63, []) else (64, [])) else (if i.val < 78 then (65, []) else (28, [0])))
    else (if i.val < 81 then (if i.val < 80 then (29, [0]) else (32, [0])) else (if i.val < 82
    then (33, [0]) else (if i.val < 83 then (30, [0]) else (31, [0]))))) else (if i.val < 89
    then (if i.val < 86 then (if i.val < 85 then (34, [0]) else (35, [0])) else (if i.val < 87
    then (38, [0]) else (if i.val < 88 then (39, [0]) else (36, [0])))) else (if i.val < 91 then
    (if i.val < 90 then (37, [0]) else (40, [0])) else (if i.val < 92 then (41, [0]) else (if
    i.val < 93 then (43, [0]) else (42, [0])))))) else (if i.val < 103 then (if i.val < 98 then
    (if i.val < 96 then (if i.val < 95 then (44, [0]) else (45, [0])) else (if i.val < 97 then
    (47, [0]) else (46, [0]))) else (if i.val < 100 then (if i.val < 99 then (48, [0]) else (49,
    [0])) else (if i.val < 101 then (51, [0]) else (if i.val < 102 then (50, [0]) else (52, [0
    ]))))) else (if i.val < 108 then (if i.val < 105 then (if i.val < 104 then (54, [0]) else
    (53, [0])) else (if i.val < 106 then (55, [0]) else (if i.val < 107 then (56, [0]) else (57,
    [0])))) else (if i.val < 110 then (if i.val < 109 then (59, [0]) else (58, [0])) else (if
    i.val < 111 then (60, [0]) else (if i.val < 112 then (61, [0]) else (63, [0]))))))) else (if
    i.val < 132 then (if i.val < 122 then (if i.val < 117 then (if i.val < 115 then (if i.val <
    114 then (62, [0]) else (64, [0])) else (if i.val < 116 then (65, [0]) else (66, []))) else
    (if i.val < 119 then (if i.val < 118 then (67, []) else (67, [0])) else (if i.val < 120 then
    (68, []) else (if i.val < 121 then (69, []) else (69, [0]))))) else (if i.val < 127 then (if
    i.val < 124 then (if i.val < 123 then (70, []) else (70, [0])) else (if i.val < 125 then
    (71, []) else (if i.val < 126 then (72, []) else (72, [0])))) else (if i.val < 129 then (if
    i.val < 128 then (73, []) else (74, [])) else (if i.val < 130 then (75, []) else (if i.val <
    131 then (75, [0]) else (76, [])))))) else (if i.val < 141 then (if i.val < 136 then (if
    i.val < 134 then (if i.val < 133 then (76, [0]) else (77, [])) else (if i.val < 135 then
    (78, []) else (78, [0]))) else (if i.val < 138 then (if i.val < 137 then (79, []) else (80,
    [])) else (if i.val < 139 then (80, [0]) else (if i.val < 140 then (81, []) else (82, [
    ]))))) else (if i.val < 146 then (if i.val < 143 then (if i.val < 142 then (82, [0]) else
    (83, [])) else (if i.val < 144 then (84, []) else (if i.val < 145 then (84, [0]) else (85, [
    ])))) else (if i.val < 148 then (if i.val < 147 then (86, []) else (87, [])) else (if i.val
    < 149 then (87, [0]) else (if i.val < 150 then (88, []) else (89, []))))))))) else (if i.val
    < 226 then (if i.val < 188 then (if i.val < 169 then (if i.val < 160 then (if i.val < 155
    then (if i.val < 153 then (if i.val < 152 then (89, [0]) else (90, [])) else (if i.val < 154
    then (91, []) else (92, []))) else (if i.val < 157 then (if i.val < 156 then (93, []) else
    (92, [0])) else (if i.val < 158 then (93, [0]) else (if i.val < 159 then (94, []) else (95,
    []))))) else (if i.val < 164 then (if i.val < 162 then (if i.val < 161 then (96, []) else
    (97, [])) else (if i.val < 163 then (96, [0]) else (97, [0]))) else (if i.val < 166 then (if
    i.val < 165 then (98, []) else (99, [])) else (if i.val < 167 then (100, []) else (if i.val
    < 168 then (100, [0]) else (101, [])))))) else (if i.val < 178 then (if i.val < 173 then (if
    i.val < 171 then (if i.val < 170 then (102, []) else (103, [])) else (if i.val < 172 then
    (103, [0]) else (104, []))) else (if i.val < 175 then (if i.val < 174 then (105, []) else
    (106, [])) else (if i.val < 176 then (106, [0]) else (if i.val < 177 then (107, []) else
    (108, []))))) else (if i.val < 183 then (if i.val < 180 then (if i.val < 179 then (108, [0])
    else (109, [])) else (if i.val < 181 then (110, []) else (if i.val < 182 then (111, []) else
    (112, [])))) else (if i.val < 185 then (if i.val < 184 then (112, [0]) else (113, [])) else
    (if i.val < 186 then (114, []) else (if i.val < 187 then (115, []) else (115, [0])))))))
    else (if i.val < 207 then (if i.val < 197 then (if i.val < 192 then (if i.val < 190 then (if
    i.val < 189 then (116, []) else (117, [])) else (if i.val < 191 then (118, []) else (119, [
    ]))) else (if i.val < 194 then (if i.val < 193 then (120, []) else (121, [])) else (if i.val
    < 195 then (122, []) else (if i.val < 196 then (123, []) else (124, []))))) else (if i.val <
    202 then (if i.val < 199 then (if i.val < 198 then (125, []) else (126, [])) else (if i.val
    < 200 then (127, []) else (if i.val < 201 then (128, []) else (129, [])))) else (if i.val <
    204 then (if i.val < 203 then (130, []) else (131, [])) else (if i.val < 205 then (132, [])
    else (if i.val < 206 then (133, []) else (134, [])))))) else (if i.val < 216 then (if i.val
    < 211 then (if i.val < 209 then (if i.val < 208 then (135, []) else (136, [])) else (if
    i.val < 210 then (137, []) else (138, []))) else (if i.val < 213 then (if i.val < 212 then
    (139, []) else (140, [])) else (if i.val < 214 then (141, []) else (if i.val < 215 then
    (142, []) else (143, []))))) else (if i.val < 221 then (if i.val < 218 then (if i.val < 217
    then (144, []) else (145, [])) else (if i.val < 219 then (146, []) else (if i.val < 220 then
    (147, []) else (148, [])))) else (if i.val < 223 then (if i.val < 222 then (149, []) else
    (150, [])) else (if i.val < 224 then (151, []) else (if i.val < 225 then (152, []) else
    (153, [])))))))) else (if i.val < 264 then (if i.val < 245 then (if i.val < 235 then (if
    i.val < 230 then (if i.val < 228 then (if i.val < 227 then (118, [0]) else (120, [0])) else
    (if i.val < 229 then (119, [0]) else (121, [0]))) else (if i.val < 232 then (if i.val < 231
    then (123, [0]) else (122, [0])) else (if i.val < 233 then (124, [0]) else (if i.val < 234
    then (125, [0]) else (126, [0]))))) else (if i.val < 240 then (if i.val < 237 then (if i.val
    < 236 then (128, [0]) else (127, [0])) else (if i.val < 238 then (129, [0]) else (if i.val <
    239 then (130, [0]) else (132, [0])))) else (if i.val < 242 then (if i.val < 241 then (131,
    [0]) else (133, [0])) else (if i.val < 243 then (134, [0]) else (if i.val < 244 then (135, [
    0]) else (137, [0])))))) else (if i.val < 254 then (if i.val < 249 then (if i.val < 247 then
    (if i.val < 246 then (136, [0]) else (138, [0])) else (if i.val < 248 then (140, [0]) else
    (139, [0]))) else (if i.val < 251 then (if i.val < 250 then (141, [0]) else (142, [0])) else
    (if i.val < 252 then (143, [0]) else (if i.val < 253 then (144, [0]) else (146, [0])))))
    else (if i.val < 259 then (if i.val < 256 then (if i.val < 255 then (145, [0]) else (147, [0
    ])) else (if i.val < 257 then (148, [0]) else (if i.val < 258 then (150, [0]) else (149, [0
    ])))) else (if i.val < 261 then (if i.val < 260 then (151, [0]) else (152, [0])) else (if
    i.val < 262 then (153, [0]) else (if i.val < 263 then (154, []) else (155, []))))))) else
    (if i.val < 283 then (if i.val < 273 then (if i.val < 268 then (if i.val < 266 then (if
    i.val < 265 then (155, [0]) else (156, [])) else (if i.val < 267 then (157, []) else (157, [
    0]))) else (if i.val < 270 then (if i.val < 269 then (158, []) else (158, [0])) else (if
    i.val < 271 then (159, []) else (if i.val < 272 then (160, []) else (161, []))))) else (if
    i.val < 278 then (if i.val < 275 then (if i.val < 274 then (161, [0]) else (162, [])) else
    (if i.val < 276 then (163, []) else (if i.val < 277 then (164, []) else (164, [0])))) else
    (if i.val < 280 then (if i.val < 279 then (165, []) else (165, [0])) else (if i.val < 281
    then (166, []) else (if i.val < 282 then (167, []) else (168, [])))))) else (if i.val < 292
    then (if i.val < 287 then (if i.val < 285 then (if i.val < 284 then (168, [0]) else (169, [
    ])) else (if i.val < 286 then (170, []) else (170, [0]))) else (if i.val < 289 then (if
    i.val < 288 then (171, []) else (172, [])) else (if i.val < 290 then (172, [0]) else (if
    i.val < 291 then (173, []) else (174, []))))) else (if i.val < 297 then (if i.val < 294 then
    (if i.val < 293 then (175, []) else (175, [0])) else (if i.val < 295 then (176, []) else (if
    i.val < 296 then (177, []) else (178, [])))) else (if i.val < 299 then (if i.val < 298 then
    (178, [0]) else (179, [])) else (if i.val < 300 then (180, []) else (if i.val < 301 then
    (180, [0]) else (181, []))))))))))

local notation "baseIndex" => Fin.ofNat _

/-- The base flag positions from which row routes begin. -/
def bases (i : Fin 182) : Fin 302 :=
  (if i.val < 91 then (if i.val < 45 then (if i.val < 22 then (if i.val < 11 then (if i.val < 5
    then (if i.val < 2 then (if i.val < 1 then baseIndex 0 else baseIndex 1) else (if i.val <
    3 then baseIndex 3 else (if i.val < 4 then baseIndex 4 else baseIndex 6))) else (if i.val
    < 8 then (if i.val < 6 then baseIndex 7 else (if i.val < 7 then baseIndex 8 else
    baseIndex 9)) else (if i.val < 9 then baseIndex 12 else (if i.val < 10 then baseIndex 13
    else baseIndex 14)))) else (if i.val < 16 then (if i.val < 13 then (if i.val < 12 then
    baseIndex 15 else baseIndex 16) else (if i.val < 14 then baseIndex 19 else (if i.val < 15
    then baseIndex 20 else baseIndex 21))) else (if i.val < 19 then (if i.val < 17 then
    baseIndex 22 else (if i.val < 18 then baseIndex 25 else baseIndex 26)) else (if i.val <
    20 then baseIndex 27 else (if i.val < 21 then baseIndex 28 else baseIndex 31))))) else
    (if i.val < 33 then (if i.val < 27 then (if i.val < 24 then (if i.val < 23 then baseIndex
    32 else baseIndex 33) else (if i.val < 25 then baseIndex 35 else (if i.val < 26 then
    baseIndex 36 else baseIndex 37))) else (if i.val < 30 then (if i.val < 28 then baseIndex
    39 else (if i.val < 29 then baseIndex 40 else baseIndex 41)) else (if i.val < 31 then
    baseIndex 42 else (if i.val < 32 then baseIndex 43 else baseIndex 44)))) else (if i.val <
    39 then (if i.val < 36 then (if i.val < 34 then baseIndex 45 else (if i.val < 35 then
    baseIndex 46 else baseIndex 47)) else (if i.val < 37 then baseIndex 48 else (if i.val <
    38 then baseIndex 49 else baseIndex 50))) else (if i.val < 42 then (if i.val < 40 then
    baseIndex 51 else (if i.val < 41 then baseIndex 52 else baseIndex 53)) else (if i.val <
    43 then baseIndex 54 else (if i.val < 44 then baseIndex 55 else baseIndex 56)))))) else
    (if i.val < 68 then (if i.val < 56 then (if i.val < 50 then (if i.val < 47 then (if i.val <
    46 then baseIndex 57 else baseIndex 58) else (if i.val < 48 then baseIndex 59 else (if
    i.val < 49 then baseIndex 60 else baseIndex 61))) else (if i.val < 53 then (if i.val < 51
    then baseIndex 62 else (if i.val < 52 then baseIndex 63 else baseIndex 64)) else (if
    i.val < 54 then baseIndex 65 else (if i.val < 55 then baseIndex 66 else baseIndex 67))))
    else (if i.val < 62 then (if i.val < 59 then (if i.val < 57 then baseIndex 68 else (if
    i.val < 58 then baseIndex 69 else baseIndex 70)) else (if i.val < 60 then baseIndex 71
    else (if i.val < 61 then baseIndex 72 else baseIndex 73))) else (if i.val < 65 then (if
    i.val < 63 then baseIndex 74 else (if i.val < 64 then baseIndex 75 else baseIndex 76))
    else (if i.val < 66 then baseIndex 77 else (if i.val < 67 then baseIndex 116 else
    baseIndex 117))))) else (if i.val < 79 then (if i.val < 73 then (if i.val < 70 then (if
    i.val < 69 then baseIndex 119 else baseIndex 120) else (if i.val < 71 then baseIndex 122
    else (if i.val < 72 then baseIndex 124 else baseIndex 125))) else (if i.val < 76 then (if
    i.val < 74 then baseIndex 127 else (if i.val < 75 then baseIndex 128 else baseIndex 129))
    else (if i.val < 77 then baseIndex 131 else (if i.val < 78 then baseIndex 133 else
    baseIndex 134)))) else (if i.val < 85 then (if i.val < 82 then (if i.val < 80 then
    baseIndex 136 else (if i.val < 81 then baseIndex 137 else baseIndex 139)) else (if i.val
    < 83 then baseIndex 140 else (if i.val < 84 then baseIndex 142 else baseIndex 143))) else
    (if i.val < 88 then (if i.val < 86 then baseIndex 145 else (if i.val < 87 then baseIndex
    146 else baseIndex 147)) else (if i.val < 89 then baseIndex 149 else (if i.val < 90 then
    baseIndex 150 else baseIndex 152))))))) else (if i.val < 136 then (if i.val < 113 then (if
    i.val < 102 then (if i.val < 96 then (if i.val < 93 then (if i.val < 92 then baseIndex 153
    else baseIndex 154) else (if i.val < 94 then baseIndex 155 else (if i.val < 95 then
    baseIndex 158 else baseIndex 159))) else (if i.val < 99 then (if i.val < 97 then
    baseIndex 160 else (if i.val < 98 then baseIndex 161 else baseIndex 164)) else (if i.val
    < 100 then baseIndex 165 else (if i.val < 101 then baseIndex 166 else baseIndex 168))))
    else (if i.val < 107 then (if i.val < 104 then (if i.val < 103 then baseIndex 169 else
    baseIndex 170) else (if i.val < 105 then baseIndex 172 else (if i.val < 106 then
    baseIndex 173 else baseIndex 174))) else (if i.val < 110 then (if i.val < 108 then
    baseIndex 176 else (if i.val < 109 then baseIndex 177 else baseIndex 179)) else (if i.val
    < 111 then baseIndex 180 else (if i.val < 112 then baseIndex 181 else baseIndex 182)))))
    else (if i.val < 124 then (if i.val < 118 then (if i.val < 115 then (if i.val < 114 then
    baseIndex 184 else baseIndex 185) else (if i.val < 116 then baseIndex 186 else (if i.val
    < 117 then baseIndex 188 else baseIndex 189))) else (if i.val < 121 then (if i.val < 119
    then baseIndex 190 else (if i.val < 120 then baseIndex 191 else baseIndex 192)) else (if
    i.val < 122 then baseIndex 193 else (if i.val < 123 then baseIndex 194 else baseIndex
    195)))) else (if i.val < 130 then (if i.val < 127 then (if i.val < 125 then baseIndex 196
    else (if i.val < 126 then baseIndex 197 else baseIndex 198)) else (if i.val < 128 then
    baseIndex 199 else (if i.val < 129 then baseIndex 200 else baseIndex 201))) else (if
    i.val < 133 then (if i.val < 131 then baseIndex 202 else (if i.val < 132 then baseIndex
    203 else baseIndex 204)) else (if i.val < 134 then baseIndex 205 else (if i.val < 135 then
    baseIndex 206 else baseIndex 207)))))) else (if i.val < 159 then (if i.val < 147 then (if
    i.val < 141 then (if i.val < 138 then (if i.val < 137 then baseIndex 208 else baseIndex
    209) else (if i.val < 139 then baseIndex 210 else (if i.val < 140 then baseIndex 211 else
    baseIndex 212))) else (if i.val < 144 then (if i.val < 142 then baseIndex 213 else (if
    i.val < 143 then baseIndex 214 else baseIndex 215)) else (if i.val < 145 then baseIndex
    216 else (if i.val < 146 then baseIndex 217 else baseIndex 218)))) else (if i.val < 153
    then (if i.val < 150 then (if i.val < 148 then baseIndex 219 else (if i.val < 149 then
    baseIndex 220 else baseIndex 221)) else (if i.val < 151 then baseIndex 222 else (if i.val
    < 152 then baseIndex 223 else baseIndex 224))) else (if i.val < 156 then (if i.val < 154
    then baseIndex 225 else (if i.val < 155 then baseIndex 262 else baseIndex 263)) else (if
    i.val < 157 then baseIndex 265 else (if i.val < 158 then baseIndex 266 else baseIndex
    268))))) else (if i.val < 170 then (if i.val < 164 then (if i.val < 161 then (if i.val < 160
    then baseIndex 270 else baseIndex 271) else (if i.val < 162 then baseIndex 272 else (if
    i.val < 163 then baseIndex 274 else baseIndex 275))) else (if i.val < 167 then (if i.val <
    165 then baseIndex 276 else (if i.val < 166 then baseIndex 278 else baseIndex 280)) else
    (if i.val < 168 then baseIndex 281 else (if i.val < 169 then baseIndex 282 else baseIndex
    284)))) else (if i.val < 176 then (if i.val < 173 then (if i.val < 171 then baseIndex 285
    else (if i.val < 172 then baseIndex 287 else baseIndex 288)) else (if i.val < 174 then
    baseIndex 290 else (if i.val < 175 then baseIndex 291 else baseIndex 292))) else (if
    i.val < 179 then (if i.val < 177 then baseIndex 294 else (if i.val < 178 then baseIndex
    295 else baseIndex 296)) else (if i.val < 180 then baseIndex 298 else (if i.val < 181 then
    baseIndex 299 else baseIndex 301))))))))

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
    then (if i.val < 2 then (if i.val < 1 then RouteRow000 else RouteRow001) else (if i.val < 3
    then RouteRow003 else (if i.val < 4 then RouteRow004 else RouteRow006))) else (if i.val < 8
    then (if i.val < 6 then RouteRow007 else (if i.val < 7 then RouteRow008 else RouteRow009))
    else (if i.val < 9 then RouteRow012 else (if i.val < 10 then RouteRow013 else
    RouteRow014)))) else (if i.val < 16 then (if i.val < 13 then (if i.val < 12 then RouteRow015
    else RouteRow016) else (if i.val < 14 then RouteRow019 else (if i.val < 15 then RouteRow020
    else RouteRow021))) else (if i.val < 19 then (if i.val < 17 then RouteRow022 else (if i.val
    < 18 then RouteRow025 else RouteRow026)) else (if i.val < 20 then RouteRow027 else (if i.val
    < 21 then RouteRow028 else RouteRow031))))) else (if i.val < 33 then (if i.val < 27 then (if
    i.val < 24 then (if i.val < 23 then RouteRow032 else RouteRow033) else (if i.val < 25 then
    RouteRow035 else (if i.val < 26 then RouteRow036 else RouteRow037))) else (if i.val < 30
    then (if i.val < 28 then RouteRow039 else (if i.val < 29 then RouteRow040 else RouteRow041))
    else (if i.val < 31 then RouteRow042 else (if i.val < 32 then RouteRow043 else
    RouteRow044)))) else (if i.val < 39 then (if i.val < 36 then (if i.val < 34 then RouteRow045
    else (if i.val < 35 then RouteRow046 else RouteRow047)) else (if i.val < 37 then RouteRow048
    else (if i.val < 38 then RouteRow049 else RouteRow050))) else (if i.val < 42 then (if i.val
    < 40 then RouteRow051 else (if i.val < 41 then RouteRow052 else RouteRow053)) else (if i.val
    < 43 then RouteRow054 else (if i.val < 44 then RouteRow055 else RouteRow056)))))) else (if
    i.val < 68 then (if i.val < 56 then (if i.val < 50 then (if i.val < 47 then (if i.val < 46
    then RouteRow057 else RouteRow058) else (if i.val < 48 then RouteRow059 else (if i.val < 49
    then RouteRow060 else RouteRow061))) else (if i.val < 53 then (if i.val < 51 then
    RouteRow062 else (if i.val < 52 then RouteRow063 else RouteRow064)) else (if i.val < 54 then
    RouteRow065 else (if i.val < 55 then RouteRow066 else RouteRow067)))) else (if i.val < 62
    then (if i.val < 59 then (if i.val < 57 then RouteRow068 else (if i.val < 58 then
    RouteRow069 else RouteRow070)) else (if i.val < 60 then RouteRow071 else (if i.val < 61 then
    RouteRow072 else RouteRow073))) else (if i.val < 65 then (if i.val < 63 then RouteRow074
    else (if i.val < 64 then RouteRow075 else RouteRow076)) else (if i.val < 66 then RouteRow077
    else (if i.val < 67 then RouteRow116 else RouteRow117))))) else (if i.val < 79 then (if
    i.val < 73 then (if i.val < 70 then (if i.val < 69 then RouteRow119 else RouteRow120) else
    (if i.val < 71 then RouteRow122 else (if i.val < 72 then RouteRow124 else RouteRow125)))
    else (if i.val < 76 then (if i.val < 74 then RouteRow127 else (if i.val < 75 then
    RouteRow128 else RouteRow129)) else (if i.val < 77 then RouteRow131 else (if i.val < 78 then
    RouteRow133 else RouteRow134)))) else (if i.val < 85 then (if i.val < 82 then (if i.val < 80
    then RouteRow136 else (if i.val < 81 then RouteRow137 else RouteRow139)) else (if i.val < 83
    then RouteRow140 else (if i.val < 84 then RouteRow142 else RouteRow143))) else (if i.val <
    88 then (if i.val < 86 then RouteRow145 else (if i.val < 87 then RouteRow146 else
    RouteRow147)) else (if i.val < 89 then RouteRow149 else (if i.val < 90 then RouteRow150 else
    RouteRow152))))))) else (if i.val < 136 then (if i.val < 113 then (if i.val < 102 then (if
    i.val < 96 then (if i.val < 93 then (if i.val < 92 then RouteRow153 else RouteRow154) else
    (if i.val < 94 then RouteRow155 else (if i.val < 95 then RouteRow158 else RouteRow159)))
    else (if i.val < 99 then (if i.val < 97 then RouteRow160 else (if i.val < 98 then
    RouteRow161 else RouteRow164)) else (if i.val < 100 then RouteRow165 else (if i.val < 101
    then RouteRow166 else RouteRow168)))) else (if i.val < 107 then (if i.val < 104 then (if
    i.val < 103 then RouteRow169 else RouteRow170) else (if i.val < 105 then RouteRow172 else
    (if i.val < 106 then RouteRow173 else RouteRow174))) else (if i.val < 110 then (if i.val <
    108 then RouteRow176 else (if i.val < 109 then RouteRow177 else RouteRow179)) else (if i.val
    < 111 then RouteRow180 else (if i.val < 112 then RouteRow181 else RouteRow182))))) else (if
    i.val < 124 then (if i.val < 118 then (if i.val < 115 then (if i.val < 114 then RouteRow184
    else RouteRow185) else (if i.val < 116 then RouteRow186 else (if i.val < 117 then
    RouteRow188 else RouteRow189))) else (if i.val < 121 then (if i.val < 119 then RouteRow190
    else (if i.val < 120 then RouteRow191 else RouteRow192)) else (if i.val < 122 then
    RouteRow193 else (if i.val < 123 then RouteRow194 else RouteRow195)))) else (if i.val < 130
    then (if i.val < 127 then (if i.val < 125 then RouteRow196 else (if i.val < 126 then
    RouteRow197 else RouteRow198)) else (if i.val < 128 then RouteRow199 else (if i.val < 129
    then RouteRow200 else RouteRow201))) else (if i.val < 133 then (if i.val < 131 then
    RouteRow202 else (if i.val < 132 then RouteRow203 else RouteRow204)) else (if i.val < 134
    then RouteRow205 else (if i.val < 135 then RouteRow206 else RouteRow207)))))) else (if i.val
    < 159 then (if i.val < 147 then (if i.val < 141 then (if i.val < 138 then (if i.val < 137
    then RouteRow208 else RouteRow209) else (if i.val < 139 then RouteRow210 else (if i.val <
    140 then RouteRow211 else RouteRow212))) else (if i.val < 144 then (if i.val < 142 then
    RouteRow213 else (if i.val < 143 then RouteRow214 else RouteRow215)) else (if i.val < 145
    then RouteRow216 else (if i.val < 146 then RouteRow217 else RouteRow218)))) else (if i.val <
    153 then (if i.val < 150 then (if i.val < 148 then RouteRow219 else (if i.val < 149 then
    RouteRow220 else RouteRow221)) else (if i.val < 151 then RouteRow222 else (if i.val < 152
    then RouteRow223 else RouteRow224))) else (if i.val < 156 then (if i.val < 154 then
    RouteRow225 else (if i.val < 155 then RouteRow262 else RouteRow263)) else (if i.val < 157
    then RouteRow265 else (if i.val < 158 then RouteRow266 else RouteRow268))))) else (if i.val
    < 170 then (if i.val < 164 then (if i.val < 161 then (if i.val < 160 then RouteRow270 else
    RouteRow271) else (if i.val < 162 then RouteRow272 else (if i.val < 163 then RouteRow274
    else RouteRow275))) else (if i.val < 167 then (if i.val < 165 then RouteRow276 else (if
    i.val < 166 then RouteRow278 else RouteRow280)) else (if i.val < 168 then RouteRow281 else
    (if i.val < 169 then RouteRow282 else RouteRow284)))) else (if i.val < 176 then (if i.val <
    173 then (if i.val < 171 then RouteRow285 else (if i.val < 172 then RouteRow287 else
    RouteRow288)) else (if i.val < 174 then RouteRow290 else (if i.val < 175 then RouteRow291
    else RouteRow292))) else (if i.val < 179 then (if i.val < 177 then RouteRow294 else (if
    i.val < 178 then RouteRow295 else RouteRow296)) else (if i.val < 180 then RouteRow298 else
    (if i.val < 181 then RouteRow299 else RouteRow301))))))))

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
  · exact rowAt _ _ 1 _ h (RouteRow001Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 3 _ h (RouteRow003Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 4 _ h (RouteRow004Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 6 _ h (RouteRow006Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 7 _ h (RouteRow007Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 8 _ h (RouteRow008Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 9 _ h (RouteRow009Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 12 _ h (RouteRow012Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 13 _ h (RouteRow013Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 14 _ h (RouteRow014Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 15 _ h (RouteRow015Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 16 _ h (RouteRow016Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 19 _ h (RouteRow019Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 20 _ h (RouteRow020Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 21 _ h (RouteRow021Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 22 _ h (RouteRow022Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 25 _ h (RouteRow025Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 26 _ h (RouteRow026Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 27 _ h (RouteRow027Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 28 _ h (RouteRow028Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 31 _ h (RouteRow031Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 32 _ h (RouteRow032Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 33 _ h (RouteRow033Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 35 _ h (RouteRow035Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 36 _ h (RouteRow036Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 37 _ h (RouteRow037Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 39 _ h (RouteRow039Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 40 _ h (RouteRow040Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 41 _ h (RouteRow041Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 42 _ h (RouteRow042Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 43 _ h (RouteRow043Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 44 _ h (RouteRow044Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 45 _ h (RouteRow045Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 46 _ h (RouteRow046Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 47 _ h (RouteRow047Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 48 _ h (RouteRow048Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 49 _ h (RouteRow049Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 50 _ h (RouteRow050Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 51 _ h (RouteRow051Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 52 _ h (RouteRow052Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 53 _ h (RouteRow053Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 54 _ h (RouteRow054Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 55 _ h (RouteRow055Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 56 _ h (RouteRow056Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 57 _ h (RouteRow057Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 58 _ h (RouteRow058Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 59 _ h (RouteRow059Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 60 _ h (RouteRow060Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 61 _ h (RouteRow061Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 62 _ h (RouteRow062Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 63 _ h (RouteRow063Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 64 _ h (RouteRow064Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 65 _ h (RouteRow065Valid j) (by decide) (by checked_rfl) (by checked_rfl)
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
  · exact rowAt _ _ 116 _ h (RouteRow116Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 117 _ h (RouteRow117Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 119 _ h (RouteRow119Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 120 _ h (RouteRow120Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 122 _ h (RouteRow122Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 124 _ h (RouteRow124Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 125 _ h (RouteRow125Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 127 _ h (RouteRow127Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 128 _ h (RouteRow128Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 129 _ h (RouteRow129Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 131 _ h (RouteRow131Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 133 _ h (RouteRow133Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 134 _ h (RouteRow134Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 136 _ h (RouteRow136Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 137 _ h (RouteRow137Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 139 _ h (RouteRow139Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 140 _ h (RouteRow140Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 142 _ h (RouteRow142Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 143 _ h (RouteRow143Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 145 _ h (RouteRow145Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 146 _ h (RouteRow146Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 147 _ h (RouteRow147Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 149 _ h (RouteRow149Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 150 _ h (RouteRow150Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 152 _ h (RouteRow152Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 153 _ h (RouteRow153Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 154 _ h (RouteRow154Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 155 _ h (RouteRow155Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 158 _ h (RouteRow158Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 159 _ h (RouteRow159Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 160 _ h (RouteRow160Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 161 _ h (RouteRow161Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 164 _ h (RouteRow164Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 165 _ h (RouteRow165Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 166 _ h (RouteRow166Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 168 _ h (RouteRow168Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 169 _ h (RouteRow169Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 170 _ h (RouteRow170Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 172 _ h (RouteRow172Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 173 _ h (RouteRow173Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 174 _ h (RouteRow174Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 176 _ h (RouteRow176Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 177 _ h (RouteRow177Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 179 _ h (RouteRow179Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 180 _ h (RouteRow180Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 181 _ h (RouteRow181Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 182 _ h (RouteRow182Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 184 _ h (RouteRow184Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 185 _ h (RouteRow185Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 186 _ h (RouteRow186Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 188 _ h (RouteRow188Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 189 _ h (RouteRow189Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 190 _ h (RouteRow190Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 191 _ h (RouteRow191Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 192 _ h (RouteRow192Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 193 _ h (RouteRow193Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 194 _ h (RouteRow194Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 195 _ h (RouteRow195Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 196 _ h (RouteRow196Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 197 _ h (RouteRow197Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 198 _ h (RouteRow198Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 199 _ h (RouteRow199Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 200 _ h (RouteRow200Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 201 _ h (RouteRow201Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 202 _ h (RouteRow202Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 203 _ h (RouteRow203Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 204 _ h (RouteRow204Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 205 _ h (RouteRow205Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 206 _ h (RouteRow206Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 207 _ h (RouteRow207Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 208 _ h (RouteRow208Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 209 _ h (RouteRow209Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 210 _ h (RouteRow210Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 211 _ h (RouteRow211Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 212 _ h (RouteRow212Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 213 _ h (RouteRow213Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 214 _ h (RouteRow214Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 215 _ h (RouteRow215Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 216 _ h (RouteRow216Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 217 _ h (RouteRow217Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 218 _ h (RouteRow218Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 219 _ h (RouteRow219Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 220 _ h (RouteRow220Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 221 _ h (RouteRow221Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 222 _ h (RouteRow222Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 223 _ h (RouteRow223Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 224 _ h (RouteRow224Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 225 _ h (RouteRow225Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 262 _ h (RouteRow262Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 263 _ h (RouteRow263Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 265 _ h (RouteRow265Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 266 _ h (RouteRow266Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 268 _ h (RouteRow268Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 270 _ h (RouteRow270Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 271 _ h (RouteRow271Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 272 _ h (RouteRow272Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 274 _ h (RouteRow274Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 275 _ h (RouteRow275Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 276 _ h (RouteRow276Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 278 _ h (RouteRow278Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 280 _ h (RouteRow280Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 281 _ h (RouteRow281Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 282 _ h (RouteRow282Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 284 _ h (RouteRow284Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 285 _ h (RouteRow285Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 287 _ h (RouteRow287Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 288 _ h (RouteRow288Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 290 _ h (RouteRow290Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 291 _ h (RouteRow291Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 292 _ h (RouteRow292Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 294 _ h (RouteRow294Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 295 _ h (RouteRow295Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 296 _ h (RouteRow296Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 298 _ h (RouteRow298Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 299 _ h (RouteRow299Valid j) (by decide) (by checked_rfl) (by checked_rfl)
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

end EN.Certificate.ReplayFlagActions.Block332
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block332 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block332

open EN.Certificate.ReplayGluingRows.Block332 (flagsSize)



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block332.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block332.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block332.keys (i.cast flagsSize)
    (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block332.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) := by
  have checked := EN.Certificate.ReplayFlagActions.Block332.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- Read the checked rational entry at indices of the block's flag list. -/
noncomputable def matrixAtFlags (i j : Fin block.flags.size) : ℚ :=
  EN.Certificate.ReplaySquareRows.Block332.matrixQ (i.cast flagsSize) (j.cast flagsSize)

theorem matrixAtFlags_eq (i j : Fin block.flags.size) :
    matrixAtFlags i j = replaySquareCoefficient block i.val j.val :=
  VerifiedFlagAction.matrixAtFlags_eq_of_size flagsSize
    EN.Certificate.ReplaySquareRows.Block332.matrixQ
    (replaySquareCoefficient block) EN.Certificate.ReplaySquareRows.Block332.matrixQ_eq i j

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
    replayBlockTerms ReplaySquareRows.Block332.matrixQ
      (reflectUpperKeys ReplayFlagActions.Block332.keys) :=
  VerifiedFlagAction.replayBlockTerms_cast flagsSize
    ReplaySquareRows.Block332.matrixQ
    ReplayFlagActions.Block332.keys

theorem termSlice_numeric (start count : ℕ) (h : start + count ≤ 302) :
    termSlice start count (flagsSize.symm ▸ h) =
      replayBlockTermsSlice ReplaySquareRows.Block332.matrixQ (reflectUpperKeys
        ReplayFlagActions.Block332.keys) start count h :=
  VerifiedFlagAction.replayBlockTermsSlice_cast flagsSize
    ReplaySquareRows.Block332.matrixQ
    ReplayFlagActions.Block332.keys start count h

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


end EN.Certificate.ReplayVerifiedBlock.Block332
end
end
