/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block346.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block346.Routes000
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitPairRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block346Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block346.PageCoordinates

/-! Check gluing witnesses and assemble the verified table for block 346. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block346.Rows -/
section

/- EN.Certificate.ReplayFlagActions.Block346.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block346



open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 339) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 339) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 0, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 339 := @Nat.sub_lt_sub_right j.val 339 0 h j.isLt
  let k : Fin 339 := ⟨j.val - 0, hj⟩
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
theorem RouteRow002Valid (j : Fin 339) (h : 2 ≤ j.val) :
    let route := (RouteRow002[j.val - 2]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 2, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 2 < 337 := @Nat.sub_lt_sub_right j.val 339 2 h j.isLt
  let k : Fin 337 := ⟨j.val - 2, hj⟩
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
theorem RouteRow006Valid (j : Fin 339) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 6, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 333 := @Nat.sub_lt_sub_right j.val 339 6 h j.isLt
  let k : Fin 333 := ⟨j.val - 6, hj⟩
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
theorem RouteRow007Valid (j : Fin 339) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 7, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 332 := @Nat.sub_lt_sub_right j.val 339 7 h j.isLt
  let k : Fin 332 := ⟨j.val - 7, hj⟩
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
theorem RouteRow008Valid (j : Fin 339) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 8, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 331 := @Nat.sub_lt_sub_right j.val 339 8 h j.isLt
  let k : Fin 331 := ⟨j.val - 8, hj⟩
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
theorem RouteRow011Valid (j : Fin 339) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 11, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 328 := @Nat.sub_lt_sub_right j.val 339 11 h j.isLt
  let k : Fin 328 := ⟨j.val - 11, hj⟩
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
theorem RouteRow012Valid (j : Fin 339) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 12, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 327 := @Nat.sub_lt_sub_right j.val 339 12 h j.isLt
  let k : Fin 327 := ⟨j.val - 12, hj⟩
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
theorem RouteRow013Valid (j : Fin 339) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 13, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 326 := @Nat.sub_lt_sub_right j.val 339 13 h j.isLt
  let k : Fin 326 := ⟨j.val - 13, hj⟩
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
theorem RouteRow014Valid (j : Fin 339) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 14, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 325 := @Nat.sub_lt_sub_right j.val 339 14 h j.isLt
  let k : Fin 325 := ⟨j.val - 14, hj⟩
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
theorem RouteRow015Valid (j : Fin 339) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 15, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 324 := @Nat.sub_lt_sub_right j.val 339 15 h j.isLt
  let k : Fin 324 := ⟨j.val - 15, hj⟩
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
theorem RouteRow018Valid (j : Fin 339) (h : 18 ≤ j.val) :
    let route := (RouteRow018[j.val - 18]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 18, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 18 < 321 := @Nat.sub_lt_sub_right j.val 339 18 h j.isLt
  let k : Fin 321 := ⟨j.val - 18, hj⟩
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
theorem RouteRow019Valid (j : Fin 339) (h : 19 ≤ j.val) :
    let route := (RouteRow019[j.val - 19]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 19, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 19 < 320 := @Nat.sub_lt_sub_right j.val 339 19 h j.isLt
  let k : Fin 320 := ⟨j.val - 19, hj⟩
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
theorem RouteRow020Valid (j : Fin 339) (h : 20 ≤ j.val) :
    let route := (RouteRow020[j.val - 20]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 20, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 20 < 319 := @Nat.sub_lt_sub_right j.val 339 20 h j.isLt
  let k : Fin 319 := ⟨j.val - 20, hj⟩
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
theorem RouteRow021Valid (j : Fin 339) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 21, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 318 := @Nat.sub_lt_sub_right j.val 339 21 h j.isLt
  let k : Fin 318 := ⟨j.val - 21, hj⟩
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
theorem RouteRow037Valid (j : Fin 339) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 37, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 302 := @Nat.sub_lt_sub_right j.val 339 37 h j.isLt
  let k : Fin 302 := ⟨j.val - 37, hj⟩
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
theorem RouteRow039Valid (j : Fin 339) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 39, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 300 := @Nat.sub_lt_sub_right j.val 339 39 h j.isLt
  let k : Fin 300 := ⟨j.val - 39, hj⟩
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
theorem RouteRow040Valid (j : Fin 339) (h : 40 ≤ j.val) :
    let route := (RouteRow040[j.val - 40]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 40, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 40 < 299 := @Nat.sub_lt_sub_right j.val 339 40 h j.isLt
  let k : Fin 299 := ⟨j.val - 40, hj⟩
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
theorem RouteRow045Valid (j : Fin 339) (h : 45 ≤ j.val) :
    let route := (RouteRow045[j.val - 45]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 45, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 45 < 294 := @Nat.sub_lt_sub_right j.val 339 45 h j.isLt
  let k : Fin 294 := ⟨j.val - 45, hj⟩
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
theorem RouteRow046Valid (j : Fin 339) (h : 46 ≤ j.val) :
    let route := (RouteRow046[j.val - 46]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 46, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 46 < 293 := @Nat.sub_lt_sub_right j.val 339 46 h j.isLt
  let k : Fin 293 := ⟨j.val - 46, hj⟩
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
theorem RouteRow047Valid (j : Fin 339) (h : 47 ≤ j.val) :
    let route := (RouteRow047[j.val - 47]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 47, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 47 < 292 := @Nat.sub_lt_sub_right j.val 339 47 h j.isLt
  let k : Fin 292 := ⟨j.val - 47, hj⟩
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
theorem RouteRow048Valid (j : Fin 339) (h : 48 ≤ j.val) :
    let route := (RouteRow048[j.val - 48]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 48, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 48 < 291 := @Nat.sub_lt_sub_right j.val 339 48 h j.isLt
  let k : Fin 291 := ⟨j.val - 48, hj⟩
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
theorem RouteRow049Valid (j : Fin 339) (h : 49 ≤ j.val) :
    let route := (RouteRow049[j.val - 49]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 49, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 49 < 290 := @Nat.sub_lt_sub_right j.val 339 49 h j.isLt
  let k : Fin 290 := ⟨j.val - 49, hj⟩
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
theorem RouteRow050Valid (j : Fin 339) (h : 50 ≤ j.val) :
    let route := (RouteRow050[j.val - 50]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 50, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 50 < 289 := @Nat.sub_lt_sub_right j.val 339 50 h j.isLt
  let k : Fin 289 := ⟨j.val - 50, hj⟩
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
theorem RouteRow051Valid (j : Fin 339) (h : 51 ≤ j.val) :
    let route := (RouteRow051[j.val - 51]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 51, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 51 < 288 := @Nat.sub_lt_sub_right j.val 339 51 h j.isLt
  let k : Fin 288 := ⟨j.val - 51, hj⟩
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
theorem RouteRow058Valid (j : Fin 339) (h : 58 ≤ j.val) :
    let route := (RouteRow058[j.val - 58]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 58, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 58 < 281 := @Nat.sub_lt_sub_right j.val 339 58 h j.isLt
  let k : Fin 281 := ⟨j.val - 58, hj⟩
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
theorem RouteRow059Valid (j : Fin 339) (h : 59 ≤ j.val) :
    let route := (RouteRow059[j.val - 59]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 59, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 59 < 280 := @Nat.sub_lt_sub_right j.val 339 59 h j.isLt
  let k : Fin 280 := ⟨j.val - 59, hj⟩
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
theorem RouteRow060Valid (j : Fin 339) (h : 60 ≤ j.val) :
    let route := (RouteRow060[j.val - 60]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 60, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 60 < 279 := @Nat.sub_lt_sub_right j.val 339 60 h j.isLt
  let k : Fin 279 := ⟨j.val - 60, hj⟩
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
theorem RouteRow061Valid (j : Fin 339) (h : 61 ≤ j.val) :
    let route := (RouteRow061[j.val - 61]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 61, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 61 < 278 := @Nat.sub_lt_sub_right j.val 339 61 h j.isLt
  let k : Fin 278 := ⟨j.val - 61, hj⟩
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
theorem RouteRow062Valid (j : Fin 339) (h : 62 ≤ j.val) :
    let route := (RouteRow062[j.val - 62]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 62, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 62 < 277 := @Nat.sub_lt_sub_right j.val 339 62 h j.isLt
  let k : Fin 277 := ⟨j.val - 62, hj⟩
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
theorem RouteRow063Valid (j : Fin 339) (h : 63 ≤ j.val) :
    let route := (RouteRow063[j.val - 63]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 63, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 63 < 276 := @Nat.sub_lt_sub_right j.val 339 63 h j.isLt
  let k : Fin 276 := ⟨j.val - 63, hj⟩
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
theorem RouteRow064Valid (j : Fin 339) (h : 64 ≤ j.val) :
    let route := (RouteRow064[j.val - 64]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 64, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 64 < 275 := @Nat.sub_lt_sub_right j.val 339 64 h j.isLt
  let k : Fin 275 := ⟨j.val - 64, hj⟩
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
theorem RouteRow065Valid (j : Fin 339) (h : 65 ≤ j.val) :
    let route := (RouteRow065[j.val - 65]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 65, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 65 < 274 := @Nat.sub_lt_sub_right j.val 339 65 h j.isLt
  let k : Fin 274 := ⟨j.val - 65, hj⟩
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
theorem RouteRow066Valid (j : Fin 339) (h : 66 ≤ j.val) :
    let route := (RouteRow066[j.val - 66]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 66, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 66 < 273 := @Nat.sub_lt_sub_right j.val 339 66 h j.isLt
  let k : Fin 273 := ⟨j.val - 66, hj⟩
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
theorem RouteRow067Valid (j : Fin 339) (h : 67 ≤ j.val) :
    let route := (RouteRow067[j.val - 67]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 67, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 67 < 272 := @Nat.sub_lt_sub_right j.val 339 67 h j.isLt
  let k : Fin 272 := ⟨j.val - 67, hj⟩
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
theorem RouteRow068Valid (j : Fin 339) (h : 68 ≤ j.val) :
    let route := (RouteRow068[j.val - 68]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 68, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 68 < 271 := @Nat.sub_lt_sub_right j.val 339 68 h j.isLt
  let k : Fin 271 := ⟨j.val - 68, hj⟩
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
theorem RouteRow069Valid (j : Fin 339) (h : 69 ≤ j.val) :
    let route := (RouteRow069[j.val - 69]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 69, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 69 < 270 := @Nat.sub_lt_sub_right j.val 339 69 h j.isLt
  let k : Fin 270 := ⟨j.val - 69, hj⟩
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
theorem RouteRow079Valid (j : Fin 339) (h : 79 ≤ j.val) :
    let route := (RouteRow079[j.val - 79]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 79, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 79 < 260 := @Nat.sub_lt_sub_right j.val 339 79 h j.isLt
  let k : Fin 260 := ⟨j.val - 79, hj⟩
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
theorem RouteRow080Valid (j : Fin 339) (h : 80 ≤ j.val) :
    let route := (RouteRow080[j.val - 80]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 80, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 80 < 259 := @Nat.sub_lt_sub_right j.val 339 80 h j.isLt
  let k : Fin 259 := ⟨j.val - 80, hj⟩
  have he : 80 + (j.val - 80) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow080OK k
  unfold RouteRow080Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow080[j.val - 80]?.getD default)
    (packedImage 1 RouteRow080Reversals (j.val - 80) == 1)
    (blockIndex 80, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 80 (by decide)] using hk)
theorem RouteRow081Valid (j : Fin 339) (h : 81 ≤ j.val) :
    let route := (RouteRow081[j.val - 81]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 81, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 81 < 258 := @Nat.sub_lt_sub_right j.val 339 81 h j.isLt
  let k : Fin 258 := ⟨j.val - 81, hj⟩
  have he : 81 + (j.val - 81) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow081OK k
  unfold RouteRow081Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow081[j.val - 81]?.getD default)
    (packedImage 1 RouteRow081Reversals (j.val - 81) == 1)
    (blockIndex 81, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 81 (by decide)] using hk)
theorem RouteRow082Valid (j : Fin 339) (h : 82 ≤ j.val) :
    let route := (RouteRow082[j.val - 82]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 82, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 82 < 257 := @Nat.sub_lt_sub_right j.val 339 82 h j.isLt
  let k : Fin 257 := ⟨j.val - 82, hj⟩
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
theorem RouteRow087Valid (j : Fin 339) (h : 87 ≤ j.val) :
    let route := (RouteRow087[j.val - 87]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 87, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 87 < 252 := @Nat.sub_lt_sub_right j.val 339 87 h j.isLt
  let k : Fin 252 := ⟨j.val - 87, hj⟩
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
theorem RouteRow088Valid (j : Fin 339) (h : 88 ≤ j.val) :
    let route := (RouteRow088[j.val - 88]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 88, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 88 < 251 := @Nat.sub_lt_sub_right j.val 339 88 h j.isLt
  let k : Fin 251 := ⟨j.val - 88, hj⟩
  have he : 88 + (j.val - 88) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow088OK k
  unfold RouteRow088Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow088[j.val - 88]?.getD default)
    (packedImage 1 RouteRow088Reversals (j.val - 88) == 1)
    (blockIndex 88, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 88 (by decide)] using hk)
theorem RouteRow132Valid (j : Fin 339) (h : 132 ≤ j.val) :
    let route := (RouteRow132[j.val - 132]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 132, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 132 < 207 := @Nat.sub_lt_sub_right j.val 339 132 h j.isLt
  let k : Fin 207 := ⟨j.val - 132, hj⟩
  have he : 132 + (j.val - 132) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow132OK k
  unfold RouteRow132Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow132[j.val - 132]?.getD default)
    (packedImage 1 RouteRow132Reversals (j.val - 132) == 1)
    (blockIndex 132, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 132 (by decide)] using hk)
theorem RouteRow134Valid (j : Fin 339) (h : 134 ≤ j.val) :
    let route := (RouteRow134[j.val - 134]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 134, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 134 < 205 := @Nat.sub_lt_sub_right j.val 339 134 h j.isLt
  let k : Fin 205 := ⟨j.val - 134, hj⟩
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
theorem RouteRow138Valid (j : Fin 339) (h : 138 ≤ j.val) :
    let route := (RouteRow138[j.val - 138]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 138, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 138 < 201 := @Nat.sub_lt_sub_right j.val 339 138 h j.isLt
  let k : Fin 201 := ⟨j.val - 138, hj⟩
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
theorem RouteRow139Valid (j : Fin 339) (h : 139 ≤ j.val) :
    let route := (RouteRow139[j.val - 139]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 139, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 139 < 200 := @Nat.sub_lt_sub_right j.val 339 139 h j.isLt
  let k : Fin 200 := ⟨j.val - 139, hj⟩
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
theorem RouteRow141Valid (j : Fin 339) (h : 141 ≤ j.val) :
    let route := (RouteRow141[j.val - 141]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 141, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 141 < 198 := @Nat.sub_lt_sub_right j.val 339 141 h j.isLt
  let k : Fin 198 := ⟨j.val - 141, hj⟩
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
theorem RouteRow143Valid (j : Fin 339) (h : 143 ≤ j.val) :
    let route := (RouteRow143[j.val - 143]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 143, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 143 < 196 := @Nat.sub_lt_sub_right j.val 339 143 h j.isLt
  let k : Fin 196 := ⟨j.val - 143, hj⟩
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
theorem RouteRow144Valid (j : Fin 339) (h : 144 ≤ j.val) :
    let route := (RouteRow144[j.val - 144]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 144, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 144 < 195 := @Nat.sub_lt_sub_right j.val 339 144 h j.isLt
  let k : Fin 195 := ⟨j.val - 144, hj⟩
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
theorem RouteRow145Valid (j : Fin 339) (h : 145 ≤ j.val) :
    let route := (RouteRow145[j.val - 145]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 145, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 145 < 194 := @Nat.sub_lt_sub_right j.val 339 145 h j.isLt
  let k : Fin 194 := ⟨j.val - 145, hj⟩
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
theorem RouteRow147Valid (j : Fin 339) (h : 147 ≤ j.val) :
    let route := (RouteRow147[j.val - 147]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 147, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 147 < 192 := @Nat.sub_lt_sub_right j.val 339 147 h j.isLt
  let k : Fin 192 := ⟨j.val - 147, hj⟩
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
theorem RouteRow148Valid (j : Fin 339) (h : 148 ≤ j.val) :
    let route := (RouteRow148[j.val - 148]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 148, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 148 < 191 := @Nat.sub_lt_sub_right j.val 339 148 h j.isLt
  let k : Fin 191 := ⟨j.val - 148, hj⟩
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
theorem RouteRow149Valid (j : Fin 339) (h : 149 ≤ j.val) :
    let route := (RouteRow149[j.val - 149]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 149, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 149 < 190 := @Nat.sub_lt_sub_right j.val 339 149 h j.isLt
  let k : Fin 190 := ⟨j.val - 149, hj⟩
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
theorem RouteRow161Valid (j : Fin 339) (h : 161 ≤ j.val) :
    let route := (RouteRow161[j.val - 161]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 161, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 161 < 178 := @Nat.sub_lt_sub_right j.val 339 161 h j.isLt
  let k : Fin 178 := ⟨j.val - 161, hj⟩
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
theorem RouteRow163Valid (j : Fin 339) (h : 163 ≤ j.val) :
    let route := (RouteRow163[j.val - 163]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 163, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 163 < 176 := @Nat.sub_lt_sub_right j.val 339 163 h j.isLt
  let k : Fin 176 := ⟨j.val - 163, hj⟩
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
theorem RouteRow164Valid (j : Fin 339) (h : 164 ≤ j.val) :
    let route := (RouteRow164[j.val - 164]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 164, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 164 < 175 := @Nat.sub_lt_sub_right j.val 339 164 h j.isLt
  let k : Fin 175 := ⟨j.val - 164, hj⟩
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
theorem RouteRow169Valid (j : Fin 339) (h : 169 ≤ j.val) :
    let route := (RouteRow169[j.val - 169]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 169, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 169 < 170 := @Nat.sub_lt_sub_right j.val 339 169 h j.isLt
  let k : Fin 170 := ⟨j.val - 169, hj⟩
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
theorem RouteRow170Valid (j : Fin 339) (h : 170 ≤ j.val) :
    let route := (RouteRow170[j.val - 170]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 170, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 170 < 169 := @Nat.sub_lt_sub_right j.val 339 170 h j.isLt
  let k : Fin 169 := ⟨j.val - 170, hj⟩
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
theorem RouteRow172Valid (j : Fin 339) (h : 172 ≤ j.val) :
    let route := (RouteRow172[j.val - 172]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 172, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 172 < 167 := @Nat.sub_lt_sub_right j.val 339 172 h j.isLt
  let k : Fin 167 := ⟨j.val - 172, hj⟩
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
theorem RouteRow173Valid (j : Fin 339) (h : 173 ≤ j.val) :
    let route := (RouteRow173[j.val - 173]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 173, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 173 < 166 := @Nat.sub_lt_sub_right j.val 339 173 h j.isLt
  let k : Fin 166 := ⟨j.val - 173, hj⟩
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
theorem RouteRow176Valid (j : Fin 339) (h : 176 ≤ j.val) :
    let route := (RouteRow176[j.val - 176]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 176, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 176 < 163 := @Nat.sub_lt_sub_right j.val 339 176 h j.isLt
  let k : Fin 163 := ⟨j.val - 176, hj⟩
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
theorem RouteRow177Valid (j : Fin 339) (h : 177 ≤ j.val) :
    let route := (RouteRow177[j.val - 177]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 177, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 177 < 162 := @Nat.sub_lt_sub_right j.val 339 177 h j.isLt
  let k : Fin 162 := ⟨j.val - 177, hj⟩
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
theorem RouteRow184Valid (j : Fin 339) (h : 184 ≤ j.val) :
    let route := (RouteRow184[j.val - 184]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 184, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 184 < 155 := @Nat.sub_lt_sub_right j.val 339 184 h j.isLt
  let k : Fin 155 := ⟨j.val - 184, hj⟩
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
theorem RouteRow185Valid (j : Fin 339) (h : 185 ≤ j.val) :
    let route := (RouteRow185[j.val - 185]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 185, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 185 < 154 := @Nat.sub_lt_sub_right j.val 339 185 h j.isLt
  let k : Fin 154 := ⟨j.val - 185, hj⟩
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
theorem RouteRow186Valid (j : Fin 339) (h : 186 ≤ j.val) :
    let route := (RouteRow186[j.val - 186]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 186, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 186 < 153 := @Nat.sub_lt_sub_right j.val 339 186 h j.isLt
  let k : Fin 153 := ⟨j.val - 186, hj⟩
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
theorem RouteRow187Valid (j : Fin 339) (h : 187 ≤ j.val) :
    let route := (RouteRow187[j.val - 187]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 187, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 187 < 152 := @Nat.sub_lt_sub_right j.val 339 187 h j.isLt
  let k : Fin 152 := ⟨j.val - 187, hj⟩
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
theorem RouteRow189Valid (j : Fin 339) (h : 189 ≤ j.val) :
    let route := (RouteRow189[j.val - 189]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 189, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 189 < 150 := @Nat.sub_lt_sub_right j.val 339 189 h j.isLt
  let k : Fin 150 := ⟨j.val - 189, hj⟩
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
theorem RouteRow190Valid (j : Fin 339) (h : 190 ≤ j.val) :
    let route := (RouteRow190[j.val - 190]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 190, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 190 < 149 := @Nat.sub_lt_sub_right j.val 339 190 h j.isLt
  let k : Fin 149 := ⟨j.val - 190, hj⟩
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
theorem RouteRow191Valid (j : Fin 339) (h : 191 ≤ j.val) :
    let route := (RouteRow191[j.val - 191]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 191, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 191 < 148 := @Nat.sub_lt_sub_right j.val 339 191 h j.isLt
  let k : Fin 148 := ⟨j.val - 191, hj⟩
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
theorem RouteRow193Valid (j : Fin 339) (h : 193 ≤ j.val) :
    let route := (RouteRow193[j.val - 193]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 193, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 193 < 146 := @Nat.sub_lt_sub_right j.val 339 193 h j.isLt
  let k : Fin 146 := ⟨j.val - 193, hj⟩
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
theorem RouteRow194Valid (j : Fin 339) (h : 194 ≤ j.val) :
    let route := (RouteRow194[j.val - 194]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 194, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 194 < 145 := @Nat.sub_lt_sub_right j.val 339 194 h j.isLt
  let k : Fin 145 := ⟨j.val - 194, hj⟩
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
theorem RouteRow195Valid (j : Fin 339) (h : 195 ≤ j.val) :
    let route := (RouteRow195[j.val - 195]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 195, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 195 < 144 := @Nat.sub_lt_sub_right j.val 339 195 h j.isLt
  let k : Fin 144 := ⟨j.val - 195, hj⟩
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
theorem RouteRow205Valid (j : Fin 339) (h : 205 ≤ j.val) :
    let route := (RouteRow205[j.val - 205]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 205, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 205 < 134 := @Nat.sub_lt_sub_right j.val 339 205 h j.isLt
  let k : Fin 134 := ⟨j.val - 205, hj⟩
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
theorem RouteRow207Valid (j : Fin 339) (h : 207 ≤ j.val) :
    let route := (RouteRow207[j.val - 207]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 207, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 207 < 132 := @Nat.sub_lt_sub_right j.val 339 207 h j.isLt
  let k : Fin 132 := ⟨j.val - 207, hj⟩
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
theorem RouteRow208Valid (j : Fin 339) (h : 208 ≤ j.val) :
    let route := (RouteRow208[j.val - 208]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 208, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 208 < 131 := @Nat.sub_lt_sub_right j.val 339 208 h j.isLt
  let k : Fin 131 := ⟨j.val - 208, hj⟩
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
theorem RouteRow213Valid (j : Fin 339) (h : 213 ≤ j.val) :
    let route := (RouteRow213[j.val - 213]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 213, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 213 < 126 := @Nat.sub_lt_sub_right j.val 339 213 h j.isLt
  let k : Fin 126 := ⟨j.val - 213, hj⟩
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
theorem RouteRow214Valid (j : Fin 339) (h : 214 ≤ j.val) :
    let route := (RouteRow214[j.val - 214]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 214, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 214 < 125 := @Nat.sub_lt_sub_right j.val 339 214 h j.isLt
  let k : Fin 125 := ⟨j.val - 214, hj⟩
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
theorem RouteRow215Valid (j : Fin 339) (h : 215 ≤ j.val) :
    let route := (RouteRow215[j.val - 215]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 215, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 215 < 124 := @Nat.sub_lt_sub_right j.val 339 215 h j.isLt
  let k : Fin 124 := ⟨j.val - 215, hj⟩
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
theorem RouteRow216Valid (j : Fin 339) (h : 216 ≤ j.val) :
    let route := (RouteRow216[j.val - 216]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 216, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 216 < 123 := @Nat.sub_lt_sub_right j.val 339 216 h j.isLt
  let k : Fin 123 := ⟨j.val - 216, hj⟩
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
theorem RouteRow217Valid (j : Fin 339) (h : 217 ≤ j.val) :
    let route := (RouteRow217[j.val - 217]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 217, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 217 < 122 := @Nat.sub_lt_sub_right j.val 339 217 h j.isLt
  let k : Fin 122 := ⟨j.val - 217, hj⟩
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
theorem RouteRow221Valid (j : Fin 339) (h : 221 ≤ j.val) :
    let route := (RouteRow221[j.val - 221]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 221, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 221 < 118 := @Nat.sub_lt_sub_right j.val 339 221 h j.isLt
  let k : Fin 118 := ⟨j.val - 221, hj⟩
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
theorem RouteRow222Valid (j : Fin 339) (h : 222 ≤ j.val) :
    let route := (RouteRow222[j.val - 222]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 222, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 222 < 117 := @Nat.sub_lt_sub_right j.val 339 222 h j.isLt
  let k : Fin 117 := ⟨j.val - 222, hj⟩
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
theorem RouteRow223Valid (j : Fin 339) (h : 223 ≤ j.val) :
    let route := (RouteRow223[j.val - 223]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 223, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 223 < 116 := @Nat.sub_lt_sub_right j.val 339 223 h j.isLt
  let k : Fin 116 := ⟨j.val - 223, hj⟩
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
theorem RouteRow224Valid (j : Fin 339) (h : 224 ≤ j.val) :
    let route := (RouteRow224[j.val - 224]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 224, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 224 < 115 := @Nat.sub_lt_sub_right j.val 339 224 h j.isLt
  let k : Fin 115 := ⟨j.val - 224, hj⟩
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
theorem RouteRow225Valid (j : Fin 339) (h : 225 ≤ j.val) :
    let route := (RouteRow225[j.val - 225]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 225, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 225 < 114 := @Nat.sub_lt_sub_right j.val 339 225 h j.isLt
  let k : Fin 114 := ⟨j.val - 225, hj⟩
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
theorem RouteRow226Valid (j : Fin 339) (h : 226 ≤ j.val) :
    let route := (RouteRow226[j.val - 226]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 226, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 226 < 113 := @Nat.sub_lt_sub_right j.val 339 226 h j.isLt
  let k : Fin 113 := ⟨j.val - 226, hj⟩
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
theorem RouteRow227Valid (j : Fin 339) (h : 227 ≤ j.val) :
    let route := (RouteRow227[j.val - 227]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 227, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 227 < 112 := @Nat.sub_lt_sub_right j.val 339 227 h j.isLt
  let k : Fin 112 := ⟨j.val - 227, hj⟩
  have he : 227 + (j.val - 227) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow227OK k
  unfold RouteRow227Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow227[j.val - 227]?.getD default)
    (packedImage 1 RouteRow227Reversals (j.val - 227) == 1)
    (blockIndex 227, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 227 (by decide)] using hk)
theorem RouteRow228Valid (j : Fin 339) (h : 228 ≤ j.val) :
    let route := (RouteRow228[j.val - 228]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 228, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 228 < 111 := @Nat.sub_lt_sub_right j.val 339 228 h j.isLt
  let k : Fin 111 := ⟨j.val - 228, hj⟩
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
theorem RouteRow229Valid (j : Fin 339) (h : 229 ≤ j.val) :
    let route := (RouteRow229[j.val - 229]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 229, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 229 < 110 := @Nat.sub_lt_sub_right j.val 339 229 h j.isLt
  let k : Fin 110 := ⟨j.val - 229, hj⟩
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
theorem RouteRow230Valid (j : Fin 339) (h : 230 ≤ j.val) :
    let route := (RouteRow230[j.val - 230]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 230, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 230 < 109 := @Nat.sub_lt_sub_right j.val 339 230 h j.isLt
  let k : Fin 109 := ⟨j.val - 230, hj⟩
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
theorem RouteRow231Valid (j : Fin 339) (h : 231 ≤ j.val) :
    let route := (RouteRow231[j.val - 231]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 231, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 231 < 108 := @Nat.sub_lt_sub_right j.val 339 231 h j.isLt
  let k : Fin 108 := ⟨j.val - 231, hj⟩
  have he : 231 + (j.val - 231) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow231OK k
  unfold RouteRow231Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow231[j.val - 231]?.getD default)
    (packedImage 1 RouteRow231Reversals (j.val - 231) == 1)
    (blockIndex 231, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 231 (by decide)] using hk)
theorem RouteRow232Valid (j : Fin 339) (h : 232 ≤ j.val) :
    let route := (RouteRow232[j.val - 232]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 232, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 232 < 107 := @Nat.sub_lt_sub_right j.val 339 232 h j.isLt
  let k : Fin 107 := ⟨j.val - 232, hj⟩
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
theorem RouteRow233Valid (j : Fin 339) (h : 233 ≤ j.val) :
    let route := (RouteRow233[j.val - 233]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 233, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 233 < 106 := @Nat.sub_lt_sub_right j.val 339 233 h j.isLt
  let k : Fin 106 := ⟨j.val - 233, hj⟩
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
theorem RouteRow244Valid (j : Fin 339) (h : 244 ≤ j.val) :
    let route := (RouteRow244[j.val - 244]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 244, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 244 < 95 := @Nat.sub_lt_sub_right j.val 339 244 h j.isLt
  let k : Fin 95 := ⟨j.val - 244, hj⟩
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
theorem RouteRow245Valid (j : Fin 339) (h : 245 ≤ j.val) :
    let route := (RouteRow245[j.val - 245]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 245, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 245 < 94 := @Nat.sub_lt_sub_right j.val 339 245 h j.isLt
  let k : Fin 94 := ⟨j.val - 245, hj⟩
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
theorem RouteRow246Valid (j : Fin 339) (h : 246 ≤ j.val) :
    let route := (RouteRow246[j.val - 246]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 246, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 246 < 93 := @Nat.sub_lt_sub_right j.val 339 246 h j.isLt
  let k : Fin 93 := ⟨j.val - 246, hj⟩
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
theorem RouteRow247Valid (j : Fin 339) (h : 247 ≤ j.val) :
    let route := (RouteRow247[j.val - 247]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 247, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 247 < 92 := @Nat.sub_lt_sub_right j.val 339 247 h j.isLt
  let k : Fin 92 := ⟨j.val - 247, hj⟩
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
theorem RouteRow252Valid (j : Fin 339) (h : 252 ≤ j.val) :
    let route := (RouteRow252[j.val - 252]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 252, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 252 < 87 := @Nat.sub_lt_sub_right j.val 339 252 h j.isLt
  let k : Fin 87 := ⟨j.val - 252, hj⟩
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
theorem RouteRow253Valid (j : Fin 339) (h : 253 ≤ j.val) :
    let route := (RouteRow253[j.val - 253]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 253, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 253 < 86 := @Nat.sub_lt_sub_right j.val 339 253 h j.isLt
  let k : Fin 86 := ⟨j.val - 253, hj⟩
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
theorem RouteRow254Valid (j : Fin 339) (h : 254 ≤ j.val) :
    let route := (RouteRow254[j.val - 254]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 254, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 254 < 85 := @Nat.sub_lt_sub_right j.val 339 254 h j.isLt
  let k : Fin 85 := ⟨j.val - 254, hj⟩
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
theorem RouteRow295Valid (j : Fin 339) (h : 295 ≤ j.val) :
    let route := (RouteRow295[j.val - 295]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 295, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 295 < 44 := @Nat.sub_lt_sub_right j.val 339 295 h j.isLt
  let k : Fin 44 := ⟨j.val - 295, hj⟩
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
theorem RouteRow297Valid (j : Fin 339) (h : 297 ≤ j.val) :
    let route := (RouteRow297[j.val - 297]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 297, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 297 < 42 := @Nat.sub_lt_sub_right j.val 339 297 h j.isLt
  let k : Fin 42 := ⟨j.val - 297, hj⟩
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
theorem RouteRow301Valid (j : Fin 339) (h : 301 ≤ j.val) :
    let route := (RouteRow301[j.val - 301]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 301, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 301 < 38 := @Nat.sub_lt_sub_right j.val 339 301 h j.isLt
  let k : Fin 38 := ⟨j.val - 301, hj⟩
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
theorem RouteRow302Valid (j : Fin 339) (h : 302 ≤ j.val) :
    let route := (RouteRow302[j.val - 302]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 302, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 302 < 37 := @Nat.sub_lt_sub_right j.val 339 302 h j.isLt
  let k : Fin 37 := ⟨j.val - 302, hj⟩
  have he : 302 + (j.val - 302) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow302OK k
  unfold RouteRow302Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow302[j.val - 302]?.getD default)
    (packedImage 1 RouteRow302Reversals (j.val - 302) == 1)
    (blockIndex 302, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 302 (by decide)] using hk)
theorem RouteRow304Valid (j : Fin 339) (h : 304 ≤ j.val) :
    let route := (RouteRow304[j.val - 304]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 304, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 304 < 35 := @Nat.sub_lt_sub_right j.val 339 304 h j.isLt
  let k : Fin 35 := ⟨j.val - 304, hj⟩
  have he : 304 + (j.val - 304) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow304OK k
  unfold RouteRow304Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow304[j.val - 304]?.getD default)
    (packedImage 1 RouteRow304Reversals (j.val - 304) == 1)
    (blockIndex 304, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 304 (by decide)] using hk)
theorem RouteRow305Valid (j : Fin 339) (h : 305 ≤ j.val) :
    let route := (RouteRow305[j.val - 305]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 305, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 305 < 34 := @Nat.sub_lt_sub_right j.val 339 305 h j.isLt
  let k : Fin 34 := ⟨j.val - 305, hj⟩
  have he : 305 + (j.val - 305) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow305OK k
  unfold RouteRow305Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow305[j.val - 305]?.getD default)
    (packedImage 1 RouteRow305Reversals (j.val - 305) == 1)
    (blockIndex 305, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 305 (by decide)] using hk)
theorem RouteRow307Valid (j : Fin 339) (h : 307 ≤ j.val) :
    let route := (RouteRow307[j.val - 307]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 307, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 307 < 32 := @Nat.sub_lt_sub_right j.val 339 307 h j.isLt
  let k : Fin 32 := ⟨j.val - 307, hj⟩
  have he : 307 + (j.val - 307) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow307OK k
  unfold RouteRow307Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow307[j.val - 307]?.getD default)
    (packedImage 1 RouteRow307Reversals (j.val - 307) == 1)
    (blockIndex 307, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 307 (by decide)] using hk)
theorem RouteRow308Valid (j : Fin 339) (h : 308 ≤ j.val) :
    let route := (RouteRow308[j.val - 308]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 308, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 308 < 31 := @Nat.sub_lt_sub_right j.val 339 308 h j.isLt
  let k : Fin 31 := ⟨j.val - 308, hj⟩
  have he : 308 + (j.val - 308) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow308OK k
  unfold RouteRow308Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow308[j.val - 308]?.getD default)
    (packedImage 1 RouteRow308Reversals (j.val - 308) == 1)
    (blockIndex 308, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 308 (by decide)] using hk)
theorem RouteRow309Valid (j : Fin 339) (h : 309 ≤ j.val) :
    let route := (RouteRow309[j.val - 309]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 309, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 309 < 30 := @Nat.sub_lt_sub_right j.val 339 309 h j.isLt
  let k : Fin 30 := ⟨j.val - 309, hj⟩
  have he : 309 + (j.val - 309) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow309OK k
  unfold RouteRow309Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow309[j.val - 309]?.getD default)
    (packedImage 1 RouteRow309Reversals (j.val - 309) == 1)
    (blockIndex 309, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 309 (by decide)] using hk)
theorem RouteRow311Valid (j : Fin 339) (h : 311 ≤ j.val) :
    let route := (RouteRow311[j.val - 311]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 311, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 311 < 28 := @Nat.sub_lt_sub_right j.val 339 311 h j.isLt
  let k : Fin 28 := ⟨j.val - 311, hj⟩
  have he : 311 + (j.val - 311) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow311OK k
  unfold RouteRow311Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow311[j.val - 311]?.getD default)
    (packedImage 1 RouteRow311Reversals (j.val - 311) == 1)
    (blockIndex 311, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 311 (by decide)] using hk)
theorem RouteRow312Valid (j : Fin 339) (h : 312 ≤ j.val) :
    let route := (RouteRow312[j.val - 312]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 312, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 312 < 27 := @Nat.sub_lt_sub_right j.val 339 312 h j.isLt
  let k : Fin 27 := ⟨j.val - 312, hj⟩
  have he : 312 + (j.val - 312) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow312OK k
  unfold RouteRow312Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow312[j.val - 312]?.getD default)
    (packedImage 1 RouteRow312Reversals (j.val - 312) == 1)
    (blockIndex 312, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 312 (by decide)] using hk)
theorem RouteRow313Valid (j : Fin 339) (h : 313 ≤ j.val) :
    let route := (RouteRow313[j.val - 313]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 313, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 313 < 26 := @Nat.sub_lt_sub_right j.val 339 313 h j.isLt
  let k : Fin 26 := ⟨j.val - 313, hj⟩
  have he : 313 + (j.val - 313) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow313OK k
  unfold RouteRow313Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow313[j.val - 313]?.getD default)
    (packedImage 1 RouteRow313Reversals (j.val - 313) == 1)
    (blockIndex 313, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 313 (by decide)] using hk)
theorem RouteRow315Valid (j : Fin 339) (h : 315 ≤ j.val) :
    let route := (RouteRow315[j.val - 315]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 315, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 315 < 24 := @Nat.sub_lt_sub_right j.val 339 315 h j.isLt
  let k : Fin 24 := ⟨j.val - 315, hj⟩
  have he : 315 + (j.val - 315) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow315OK k
  unfold RouteRow315Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow315[j.val - 315]?.getD default)
    (packedImage 1 RouteRow315Reversals (j.val - 315) == 1)
    (blockIndex 315, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 315 (by decide)] using hk)
theorem RouteRow327Valid (j : Fin 339) (h : 327 ≤ j.val) :
    let route := (RouteRow327[j.val - 327]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 327, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 327 < 12 := @Nat.sub_lt_sub_right j.val 339 327 h j.isLt
  let k : Fin 12 := ⟨j.val - 327, hj⟩
  have he : 327 + (j.val - 327) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow327OK k
  unfold RouteRow327Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow327[j.val - 327]?.getD default)
    (packedImage 1 RouteRow327Reversals (j.val - 327) == 1)
    (blockIndex 327, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 327 (by decide)] using hk)
theorem RouteRow329Valid (j : Fin 339) (h : 329 ≤ j.val) :
    let route := (RouteRow329[j.val - 329]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 329, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 329 < 10 := @Nat.sub_lt_sub_right j.val 339 329 h j.isLt
  let k : Fin 10 := ⟨j.val - 329, hj⟩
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
theorem RouteRow330Valid (j : Fin 339) (h : 330 ≤ j.val) :
    let route := (RouteRow330[j.val - 330]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 330, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 330 < 9 := @Nat.sub_lt_sub_right j.val 339 330 h j.isLt
  let k : Fin 9 := ⟨j.val - 330, hj⟩
  have he : 330 + (j.val - 330) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow330OK k
  unfold RouteRow330Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow330[j.val - 330]?.getD default)
    (packedImage 1 RouteRow330Reversals (j.val - 330) == 1)
    (blockIndex 330, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 330 (by decide)] using hk)
theorem RouteRow335Valid (j : Fin 339) (h : 335 ≤ j.val) :
    let route := (RouteRow335[j.val - 335]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 335, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 335 < 4 := @Nat.sub_lt_sub_right j.val 339 335 h j.isLt
  let k : Fin 4 := ⟨j.val - 335, hj⟩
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
theorem RouteRow336Valid (j : Fin 339) (h : 336 ≤ j.val) :
    let route := (RouteRow336[j.val - 336]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 336, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 336 < 3 := @Nat.sub_lt_sub_right j.val 339 336 h j.isLt
  let k : Fin 3 := ⟨j.val - 336, hj⟩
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
theorem RouteRow338Valid (j : Fin 339) (h : 338 ≤ j.val) :
    let route := (RouteRow338[j.val - 338]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 338, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 338 < 1 := @Nat.sub_lt_sub_right j.val 339 338 h j.isLt
  let k : Fin 1 := ⟨j.val - 338, hj⟩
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

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 339) : Fin 119 × List (Fin 2) :=
  (if i.val < 169 then (if i.val < 84 then (if i.val < 42 then (if i.val < 21 then (if i.val <
    10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then (0, []) else (0, [0])) else
    (if i.val < 3 then (1, []) else (if i.val < 4 then (0, [1]) else (0, [1, 0])))) else (if
    i.val < 7 then (if i.val < 6 then (1, [1]) else (2, [])) else (if i.val < 8 then (3, [])
    else (if i.val < 9 then (4, []) else (3, [0]))))) else (if i.val < 15 then (if i.val < 12
    then (if i.val < 11 then (4, [0]) else (5, [])) else (if i.val < 13 then (6, []) else (if
    i.val < 14 then (7, []) else (8, [])))) else (if i.val < 18 then (if i.val < 16 then (9, [])
    else (if i.val < 17 then (8, [0]) else (9, [0]))) else (if i.val < 19 then (10, []) else (if
    i.val < 20 then (11, []) else (12, [])))))) else (if i.val < 31 then (if i.val < 26 then (if
    i.val < 23 then (if i.val < 22 then (13, []) else (8, [1])) else (if i.val < 24 then (9, [1
    ]) else (if i.val < 25 then (8, [1, 0]) else (9, [1, 0])))) else (if i.val < 28 then (if
    i.val < 27 then (10, [1]) else (11, [1])) else (if i.val < 29 then (3, [1]) else (if i.val <
    30 then (4, [1]) else (3, [1, 0]))))) else (if i.val < 36 then (if i.val < 33 then (if i.val
    < 32 then (4, [1, 0]) else (5, [1])) else (if i.val < 34 then (6, [1]) else (if i.val < 35
    then (7, [1]) else (12, [1])))) else (if i.val < 39 then (if i.val < 37 then (13, [1]) else
    (if i.val < 38 then (14, []) else (14, [0]))) else (if i.val < 40 then (15, []) else (if
    i.val < 41 then (16, []) else (14, [1]))))))) else (if i.val < 63 then (if i.val < 52 then
    (if i.val < 47 then (if i.val < 44 then (if i.val < 43 then (14, [1, 0]) else (15, [1]))
    else (if i.val < 45 then (16, [1]) else (if i.val < 46 then (17, []) else (18, [])))) else
    (if i.val < 49 then (if i.val < 48 then (19, []) else (20, [])) else (if i.val < 50 then
    (21, []) else (if i.val < 51 then (22, []) else (23, []))))) else (if i.val < 57 then (if
    i.val < 54 then (if i.val < 53 then (18, [1]) else (19, [1])) else (if i.val < 55 then (20,
    [1]) else (if i.val < 56 then (21, [1]) else (22, [1])))) else (if i.val < 60 then (if i.val
    < 58 then (23, [1]) else (if i.val < 59 then (24, []) else (25, []))) else (if i.val < 61
    then (26, []) else (if i.val < 62 then (27, []) else (28, [])))))) else (if i.val < 73 then
    (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then (29, []) else (30, [])) else (if
    i.val < 66 then (31, []) else (if i.val < 67 then (32, []) else (33, [])))) else (if i.val <
    70 then (if i.val < 69 then (34, []) else (35, [])) else (if i.val < 71 then (31, [1]) else
    (if i.val < 72 then (32, [1]) else (33, [1]))))) else (if i.val < 78 then (if i.val < 75
    then (if i.val < 74 then (27, [1]) else (28, [1])) else (if i.val < 76 then (29, [1]) else
    (if i.val < 77 then (30, [1]) else (34, [1])))) else (if i.val < 81 then (if i.val < 79 then
    (35, [1]) else (if i.val < 80 then (36, []) else (37, []))) else (if i.val < 82 then (38, [
    ]) else (if i.val < 83 then (39, []) else (36, [1])))))))) else (if i.val < 126 then (if
    i.val < 105 then (if i.val < 94 then (if i.val < 89 then (if i.val < 86 then (if i.val < 85
    then (37, [1]) else (38, [1])) else (if i.val < 87 then (39, [1]) else (if i.val < 88 then
    (40, []) else (41, [])))) else (if i.val < 91 then (if i.val < 90 then (20, [0]) else (21, [
    0])) else (if i.val < 92 then (18, [0]) else (if i.val < 93 then (19, [0]) else (22, [0
    ]))))) else (if i.val < 99 then (if i.val < 96 then (if i.val < 95 then (23, [0]) else (20,
    [1, 0])) else (if i.val < 97 then (21, [1, 0]) else (if i.val < 98 then (18, [1, 0]) else
    (19, [1, 0])))) else (if i.val < 102 then (if i.val < 100 then (22, [1, 0]) else (if i.val <
    101 then (23, [1, 0]) else (24, [0]))) else (if i.val < 103 then (25, [0]) else (if i.val <
    104 then (26, [0]) else (28, [0])))))) else (if i.val < 115 then (if i.val < 110 then (if
    i.val < 107 then (if i.val < 106 then (27, [0]) else (29, [0])) else (if i.val < 108 then
    (30, [0]) else (if i.val < 109 then (32, [0]) else (31, [0])))) else (if i.val < 112 then
    (if i.val < 111 then (33, [0]) else (34, [0])) else (if i.val < 113 then (35, [0]) else (if
    i.val < 114 then (32, [1, 0]) else (31, [1, 0]))))) else (if i.val < 120 then (if i.val <
    117 then (if i.val < 116 then (33, [1, 0]) else (28, [1, 0])) else (if i.val < 118 then (27,
    [1, 0]) else (if i.val < 119 then (29, [1, 0]) else (30, [1, 0])))) else (if i.val < 123
    then (if i.val < 121 then (34, [1, 0]) else (if i.val < 122 then (35, [1, 0]) else (37, [0
    ]))) else (if i.val < 124 then (36, [0]) else (if i.val < 125 then (38, [0]) else (39, [0
    ]))))))) else (if i.val < 147 then (if i.val < 136 then (if i.val < 131 then (if i.val < 128
    then (if i.val < 127 then (37, [1, 0]) else (36, [1, 0])) else (if i.val < 129 then (38, [1,
    0]) else (if i.val < 130 then (39, [1, 0]) else (40, [0])))) else (if i.val < 133 then (if
    i.val < 132 then (41, [0]) else (42, [])) else (if i.val < 134 then (42, [0]) else (if i.val
    < 135 then (43, []) else (42, [1]))))) else (if i.val < 141 then (if i.val < 138 then (if
    i.val < 137 then (42, [1, 0]) else (43, [1])) else (if i.val < 139 then (44, []) else (if
    i.val < 140 then (45, []) else (45, [0])))) else (if i.val < 144 then (if i.val < 142 then
    (46, []) else (if i.val < 143 then (46, [0]) else (47, []))) else (if i.val < 145 then (48,
    []) else (if i.val < 146 then (49, []) else (49, [0])))))) else (if i.val < 158 then (if
    i.val < 152 then (if i.val < 149 then (if i.val < 148 then (50, []) else (51, [])) else (if
    i.val < 150 then (52, []) else (if i.val < 151 then (52, [0]) else (49, [1])))) else (if
    i.val < 155 then (if i.val < 153 then (49, [1, 0]) else (if i.val < 154 then (50, [1]) else
    (46, [1]))) else (if i.val < 156 then (46, [1, 0]) else (if i.val < 157 then (47, [1]) else
    (48, [1]))))) else (if i.val < 163 then (if i.val < 160 then (if i.val < 159 then (51, [1])
    else (52, [1])) else (if i.val < 161 then (52, [1, 0]) else (if i.val < 162 then (53, [])
    else (53, [0])))) else (if i.val < 166 then (if i.val < 164 then (54, []) else (if i.val <
    165 then (55, []) else (53, [1]))) else (if i.val < 167 then (53, [1, 0]) else (if i.val <
    168 then (54, [1]) else (55, [1]))))))))) else (if i.val < 254 then (if i.val < 211 then (if
    i.val < 190 then (if i.val < 179 then (if i.val < 174 then (if i.val < 171 then (if i.val <
    170 then (56, []) else (57, [])) else (if i.val < 172 then (57, [0]) else (if i.val < 173
    then (58, []) else (59, [])))) else (if i.val < 176 then (if i.val < 175 then (58, [0]) else
    (59, [0])) else (if i.val < 177 then (60, []) else (if i.val < 178 then (61, []) else (58, [
    1]))))) else (if i.val < 184 then (if i.val < 181 then (if i.val < 180 then (59, [1]) else
    (58, [1, 0])) else (if i.val < 182 then (59, [1, 0]) else (if i.val < 183 then (60, [1])
    else (61, [1])))) else (if i.val < 187 then (if i.val < 185 then (62, []) else (if i.val <
    186 then (63, []) else (64, []))) else (if i.val < 188 then (65, []) else (if i.val < 189
    then (65, [0]) else (66, [])))))) else (if i.val < 200 then (if i.val < 195 then (if i.val <
    192 then (if i.val < 191 then (67, []) else (68, [])) else (if i.val < 193 then (68, [0])
    else (if i.val < 194 then (69, []) else (70, [])))) else (if i.val < 197 then (if i.val <
    196 then (71, []) else (68, [1])) else (if i.val < 198 then (68, [1, 0]) else (if i.val <
    199 then (69, [1]) else (65, [1]))))) else (if i.val < 205 then (if i.val < 202 then (if
    i.val < 201 then (65, [1, 0]) else (66, [1])) else (if i.val < 203 then (67, [1]) else (if
    i.val < 204 then (70, [1]) else (71, [1])))) else (if i.val < 208 then (if i.val < 206 then
    (72, []) else (if i.val < 207 then (72, [0]) else (73, []))) else (if i.val < 209 then (74,
    []) else (if i.val < 210 then (72, [1]) else (72, [1, 0]))))))) else (if i.val < 232 then
    (if i.val < 221 then (if i.val < 216 then (if i.val < 213 then (if i.val < 212 then (73, [1
    ]) else (74, [1])) else (if i.val < 214 then (75, []) else (if i.val < 215 then (76, [])
    else (77, [])))) else (if i.val < 218 then (if i.val < 217 then (78, []) else (79, [])) else
    (if i.val < 219 then (77, [1]) else (if i.val < 220 then (78, [1]) else (79, [1]))))) else
    (if i.val < 226 then (if i.val < 223 then (if i.val < 222 then (80, []) else (81, [])) else
    (if i.val < 224 then (82, []) else (if i.val < 225 then (83, []) else (84, [])))) else (if
    i.val < 229 then (if i.val < 227 then (85, []) else (if i.val < 228 then (86, []) else (87,
    []))) else (if i.val < 230 then (88, []) else (if i.val < 231 then (89, []) else (90, [
    ])))))) else (if i.val < 243 then (if i.val < 237 then (if i.val < 234 then (if i.val < 233
    then (91, []) else (92, [])) else (if i.val < 235 then (87, [1]) else (if i.val < 236 then
    (88, [1]) else (89, [1])))) else (if i.val < 240 then (if i.val < 238 then (83, [1]) else
    (if i.val < 239 then (84, [1]) else (85, [1]))) else (if i.val < 241 then (86, [1]) else (if
    i.val < 242 then (90, [1]) else (91, [1]))))) else (if i.val < 248 then (if i.val < 245 then
    (if i.val < 244 then (92, [1]) else (93, [])) else (if i.val < 246 then (94, []) else (if
    i.val < 247 then (95, []) else (96, [])))) else (if i.val < 251 then (if i.val < 249 then
    (93, [1]) else (if i.val < 250 then (94, [1]) else (95, [1]))) else (if i.val < 252 then
    (96, [1]) else (if i.val < 253 then (97, []) else (98, [])))))))) else (if i.val < 296 then
    (if i.val < 275 then (if i.val < 264 then (if i.val < 259 then (if i.val < 256 then (if
    i.val < 255 then (99, []) else (78, [0])) else (if i.val < 257 then (77, [0]) else (if i.val
    < 258 then (79, [0]) else (78, [1, 0])))) else (if i.val < 261 then (if i.val < 260 then
    (77, [1, 0]) else (79, [1, 0])) else (if i.val < 262 then (80, [0]) else (if i.val < 263
    then (81, [0]) else (82, [0]))))) else (if i.val < 269 then (if i.val < 266 then (if i.val <
    265 then (84, [0]) else (83, [0])) else (if i.val < 267 then (85, [0]) else (if i.val < 268
    then (86, [0]) else (88, [0])))) else (if i.val < 272 then (if i.val < 270 then (87, [0])
    else (if i.val < 271 then (89, [0]) else (90, [0]))) else (if i.val < 273 then (91, [0])
    else (if i.val < 274 then (92, [0]) else (88, [1, 0])))))) else (if i.val < 285 then (if
    i.val < 280 then (if i.val < 277 then (if i.val < 276 then (87, [1, 0]) else (89, [1, 0]))
    else (if i.val < 278 then (84, [1, 0]) else (if i.val < 279 then (83, [1, 0]) else (85, [1,
    0])))) else (if i.val < 282 then (if i.val < 281 then (86, [1, 0]) else (90, [1, 0])) else
    (if i.val < 283 then (91, [1, 0]) else (if i.val < 284 then (92, [1, 0]) else (94, [0])))))
    else (if i.val < 290 then (if i.val < 287 then (if i.val < 286 then (93, [0]) else (95, [0
    ])) else (if i.val < 288 then (96, [0]) else (if i.val < 289 then (94, [1, 0]) else (93, [1,
    0])))) else (if i.val < 293 then (if i.val < 291 then (95, [1, 0]) else (if i.val < 292 then
    (96, [1, 0]) else (97, [0]))) else (if i.val < 294 then (98, [0]) else (if i.val < 295 then
    (99, [0]) else (100, []))))))) else (if i.val < 317 then (if i.val < 306 then (if i.val <
    301 then (if i.val < 298 then (if i.val < 297 then (100, [0]) else (101, [])) else (if i.val
    < 299 then (100, [1]) else (if i.val < 300 then (100, [1, 0]) else (101, [1])))) else (if
    i.val < 303 then (if i.val < 302 then (102, []) else (103, [])) else (if i.val < 304 then
    (103, [0]) else (if i.val < 305 then (104, []) else (105, []))))) else (if i.val < 311 then
    (if i.val < 308 then (if i.val < 307 then (105, [0]) else (106, [])) else (if i.val < 309
    then (107, []) else (if i.val < 310 then (108, []) else (108, [0])))) else (if i.val < 314
    then (if i.val < 312 then (109, []) else (if i.val < 313 then (110, []) else (111, [])))
    else (if i.val < 315 then (111, [0]) else (if i.val < 316 then (112, []) else (108, [1
    ])))))) else (if i.val < 328 then (if i.val < 322 then (if i.val < 319 then (if i.val < 318
    then (108, [1, 0]) else (109, [1])) else (if i.val < 320 then (105, [1]) else (if i.val <
    321 then (105, [1, 0]) else (106, [1])))) else (if i.val < 325 then (if i.val < 323 then
    (107, [1]) else (if i.val < 324 then (110, [1]) else (111, [1]))) else (if i.val < 326 then
    (111, [1, 0]) else (if i.val < 327 then (112, [1]) else (113, []))))) else (if i.val < 333
    then (if i.val < 330 then (if i.val < 329 then (113, [0]) else (114, [])) else (if i.val <
    331 then (115, []) else (if i.val < 332 then (113, [1]) else (113, [1, 0])))) else (if i.val
    < 336 then (if i.val < 334 then (114, [1]) else (if i.val < 335 then (115, [1]) else (116, [
    ]))) else (if i.val < 337 then (117, []) else (if i.val < 338 then (117, [0]) else (118, [
    ]))))))))))

local notation "baseIndex" => Fin.ofNat _

/-- The base flag positions from which row routes begin. -/
def bases (i : Fin 119) : Fin 339 :=
  (if i.val < 59 then (if i.val < 29 then (if i.val < 14 then (if i.val < 7 then (if i.val < 3
    then (if i.val < 1 then baseIndex 0 else (if i.val < 2 then baseIndex 2 else baseIndex
    6)) else (if i.val < 5 then (if i.val < 4 then baseIndex 7 else baseIndex 8) else (if
    i.val < 6 then baseIndex 11 else baseIndex 12))) else (if i.val < 10 then (if i.val < 8
    then baseIndex 13 else (if i.val < 9 then baseIndex 14 else baseIndex 15)) else (if i.val
    < 12 then (if i.val < 11 then baseIndex 18 else baseIndex 19) else (if i.val < 13 then
    baseIndex 20 else baseIndex 21)))) else (if i.val < 21 then (if i.val < 17 then (if i.val
    < 15 then baseIndex 37 else (if i.val < 16 then baseIndex 39 else baseIndex 40)) else (if
    i.val < 19 then (if i.val < 18 then baseIndex 45 else baseIndex 46) else (if i.val < 20
    then baseIndex 47 else baseIndex 48))) else (if i.val < 25 then (if i.val < 23 then (if
    i.val < 22 then baseIndex 49 else baseIndex 50) else (if i.val < 24 then baseIndex 51
    else baseIndex 58)) else (if i.val < 27 then (if i.val < 26 then baseIndex 59 else
    baseIndex 60) else (if i.val < 28 then baseIndex 61 else baseIndex 62))))) else (if i.val
    < 44 then (if i.val < 36 then (if i.val < 32 then (if i.val < 30 then baseIndex 63 else (if
    i.val < 31 then baseIndex 64 else baseIndex 65)) else (if i.val < 34 then (if i.val < 33
    then baseIndex 66 else baseIndex 67) else (if i.val < 35 then baseIndex 68 else
    baseIndex 69))) else (if i.val < 40 then (if i.val < 38 then (if i.val < 37 then baseIndex
    79 else baseIndex 80) else (if i.val < 39 then baseIndex 81 else baseIndex 82)) else (if
    i.val < 42 then (if i.val < 41 then baseIndex 87 else baseIndex 88) else (if i.val < 43
    then baseIndex 132 else baseIndex 134)))) else (if i.val < 51 then (if i.val < 47 then (if
    i.val < 45 then baseIndex 138 else (if i.val < 46 then baseIndex 139 else baseIndex 141))
    else (if i.val < 49 then (if i.val < 48 then baseIndex 143 else baseIndex 144) else (if
    i.val < 50 then baseIndex 145 else baseIndex 147))) else (if i.val < 55 then (if i.val <
    53 then (if i.val < 52 then baseIndex 148 else baseIndex 149) else (if i.val < 54 then
    baseIndex 161 else baseIndex 163)) else (if i.val < 57 then (if i.val < 56 then baseIndex
    164 else baseIndex 169) else (if i.val < 58 then baseIndex 170 else baseIndex 172))))))
    else (if i.val < 89 then (if i.val < 74 then (if i.val < 66 then (if i.val < 62 then (if
    i.val < 60 then baseIndex 173 else (if i.val < 61 then baseIndex 176 else baseIndex 177))
    else (if i.val < 64 then (if i.val < 63 then baseIndex 184 else baseIndex 185) else (if
    i.val < 65 then baseIndex 186 else baseIndex 187))) else (if i.val < 70 then (if i.val <
    68 then (if i.val < 67 then baseIndex 189 else baseIndex 190) else (if i.val < 69 then
    baseIndex 191 else baseIndex 193)) else (if i.val < 72 then (if i.val < 71 then baseIndex
    194 else baseIndex 195) else (if i.val < 73 then baseIndex 205 else baseIndex 207))))
    else (if i.val < 81 then (if i.val < 77 then (if i.val < 75 then baseIndex 208 else (if
    i.val < 76 then baseIndex 213 else baseIndex 214)) else (if i.val < 79 then (if i.val < 78
    then baseIndex 215 else baseIndex 216) else (if i.val < 80 then baseIndex 217 else
    baseIndex 221))) else (if i.val < 85 then (if i.val < 83 then (if i.val < 82 then
    baseIndex 222 else baseIndex 223) else (if i.val < 84 then baseIndex 224 else baseIndex
    225)) else (if i.val < 87 then (if i.val < 86 then baseIndex 226 else baseIndex 227) else
    (if i.val < 88 then baseIndex 228 else baseIndex 229))))) else (if i.val < 104 then (if
    i.val < 96 then (if i.val < 92 then (if i.val < 90 then baseIndex 230 else (if i.val < 91
    then baseIndex 231 else baseIndex 232)) else (if i.val < 94 then (if i.val < 93 then
    baseIndex 233 else baseIndex 244) else (if i.val < 95 then baseIndex 245 else baseIndex
    246))) else (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then baseIndex 247 else
    baseIndex 252) else (if i.val < 99 then baseIndex 253 else baseIndex 254)) else (if i.val
    < 102 then (if i.val < 101 then baseIndex 295 else baseIndex 297) else (if i.val < 103
    then baseIndex 301 else baseIndex 302)))) else (if i.val < 111 then (if i.val < 107 then
    (if i.val < 105 then baseIndex 304 else (if i.val < 106 then baseIndex 305 else baseIndex
    307)) else (if i.val < 109 then (if i.val < 108 then baseIndex 308 else baseIndex 309)
    else (if i.val < 110 then baseIndex 311 else baseIndex 312))) else (if i.val < 115 then
    (if i.val < 113 then (if i.val < 112 then baseIndex 313 else baseIndex 315) else (if i.val
    < 114 then baseIndex 327 else baseIndex 329)) else (if i.val < 117 then (if i.val < 116
    then baseIndex 330 else baseIndex 335) else (if i.val < 118 then baseIndex 336 else
    baseIndex 338)))))))

/-- The base flag position of the selected flag's row route. -/
def firstBase (i : Fin 339) : Fin 339 := bases (firstRoute i).1

/-- The validity condition for the selected row route's first flag. -/
abbrev firstClassCheck (i : Fin 339) : Prop :=
  (sizedRun flagsSize actions (firstRoute i).2 i i).1.val = (firstBase i).val ∧ firstBase i ≤ i ∧
    ∀ g, firstBase (sizedImage flagsSize actions g i) = firstBase i

theorem firstClassPart0 : ∀ i : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (0 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart1 : ∀ i : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (1 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart2 : ∀ i : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (2 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart3 : ∀ i : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (3 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart4 : ∀ i : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (4 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart5 : ∀ i : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (5 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart6 : ∀ i : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (6 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart7 : ∀ i : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (7 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart8 : ∀ i : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (8 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart9 : ∀ i : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (9 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart10 : ∀ i : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (10 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart11 : ∀ i : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (11 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart12 : ∀ i : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (12 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart13 : ∀ i : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (13 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart14 : ∀ i : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (14 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart15 : ∀ i : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (15 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart16 : ∀ i : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (16 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart17 : ∀ i : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (17 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart18 : ∀ i : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (18 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart19 : ∀ i : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (19 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart20 : ∀ i : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (20 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart21 : ∀ i : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (21 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel

theorem firstClassAll : ∀ i : Fin 339, firstClassCheck i := by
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

/-- The cell routes for the selected base flag positions. -/
def routeRows (i : Fin 119) : Array (Route 2) :=
  (if i.val < 59 then (if i.val < 29 then (if i.val < 14 then (if i.val < 7 then (if i.val < 3
    then (if i.val < 1 then RouteRow000 else (if i.val < 2 then RouteRow002 else RouteRow006))
    else (if i.val < 5 then (if i.val < 4 then RouteRow007 else RouteRow008) else (if i.val < 6
    then RouteRow011 else RouteRow012))) else (if i.val < 10 then (if i.val < 8 then RouteRow013
    else (if i.val < 9 then RouteRow014 else RouteRow015)) else (if i.val < 12 then (if i.val <
    11 then RouteRow018 else RouteRow019) else (if i.val < 13 then RouteRow020 else
    RouteRow021)))) else (if i.val < 21 then (if i.val < 17 then (if i.val < 15 then RouteRow037
    else (if i.val < 16 then RouteRow039 else RouteRow040)) else (if i.val < 19 then (if i.val <
    18 then RouteRow045 else RouteRow046) else (if i.val < 20 then RouteRow047 else
    RouteRow048))) else (if i.val < 25 then (if i.val < 23 then (if i.val < 22 then RouteRow049
    else RouteRow050) else (if i.val < 24 then RouteRow051 else RouteRow058)) else (if i.val <
    27 then (if i.val < 26 then RouteRow059 else RouteRow060) else (if i.val < 28 then
    RouteRow061 else RouteRow062))))) else (if i.val < 44 then (if i.val < 36 then (if i.val <
    32 then (if i.val < 30 then RouteRow063 else (if i.val < 31 then RouteRow064 else
    RouteRow065)) else (if i.val < 34 then (if i.val < 33 then RouteRow066 else RouteRow067)
    else (if i.val < 35 then RouteRow068 else RouteRow069))) else (if i.val < 40 then (if i.val
    < 38 then (if i.val < 37 then RouteRow079 else RouteRow080) else (if i.val < 39 then
    RouteRow081 else RouteRow082)) else (if i.val < 42 then (if i.val < 41 then RouteRow087 else
    RouteRow088) else (if i.val < 43 then RouteRow132 else RouteRow134)))) else (if i.val < 51
    then (if i.val < 47 then (if i.val < 45 then RouteRow138 else (if i.val < 46 then
    RouteRow139 else RouteRow141)) else (if i.val < 49 then (if i.val < 48 then RouteRow143 else
    RouteRow144) else (if i.val < 50 then RouteRow145 else RouteRow147))) else (if i.val < 55
    then (if i.val < 53 then (if i.val < 52 then RouteRow148 else RouteRow149) else (if i.val <
    54 then RouteRow161 else RouteRow163)) else (if i.val < 57 then (if i.val < 56 then
    RouteRow164 else RouteRow169) else (if i.val < 58 then RouteRow170 else RouteRow172))))))
    else (if i.val < 89 then (if i.val < 74 then (if i.val < 66 then (if i.val < 62 then (if
    i.val < 60 then RouteRow173 else (if i.val < 61 then RouteRow176 else RouteRow177)) else (if
    i.val < 64 then (if i.val < 63 then RouteRow184 else RouteRow185) else (if i.val < 65 then
    RouteRow186 else RouteRow187))) else (if i.val < 70 then (if i.val < 68 then (if i.val < 67
    then RouteRow189 else RouteRow190) else (if i.val < 69 then RouteRow191 else RouteRow193))
    else (if i.val < 72 then (if i.val < 71 then RouteRow194 else RouteRow195) else (if i.val <
    73 then RouteRow205 else RouteRow207)))) else (if i.val < 81 then (if i.val < 77 then (if
    i.val < 75 then RouteRow208 else (if i.val < 76 then RouteRow213 else RouteRow214)) else (if
    i.val < 79 then (if i.val < 78 then RouteRow215 else RouteRow216) else (if i.val < 80 then
    RouteRow217 else RouteRow221))) else (if i.val < 85 then (if i.val < 83 then (if i.val < 82
    then RouteRow222 else RouteRow223) else (if i.val < 84 then RouteRow224 else RouteRow225))
    else (if i.val < 87 then (if i.val < 86 then RouteRow226 else RouteRow227) else (if i.val <
    88 then RouteRow228 else RouteRow229))))) else (if i.val < 104 then (if i.val < 96 then (if
    i.val < 92 then (if i.val < 90 then RouteRow230 else (if i.val < 91 then RouteRow231 else
    RouteRow232)) else (if i.val < 94 then (if i.val < 93 then RouteRow233 else RouteRow244)
    else (if i.val < 95 then RouteRow245 else RouteRow246))) else (if i.val < 100 then (if i.val
    < 98 then (if i.val < 97 then RouteRow247 else RouteRow252) else (if i.val < 99 then
    RouteRow253 else RouteRow254)) else (if i.val < 102 then (if i.val < 101 then RouteRow295
    else RouteRow297) else (if i.val < 103 then RouteRow301 else RouteRow302)))) else (if i.val
    < 111 then (if i.val < 107 then (if i.val < 105 then RouteRow304 else (if i.val < 106 then
    RouteRow305 else RouteRow307)) else (if i.val < 109 then (if i.val < 108 then RouteRow308
    else RouteRow309) else (if i.val < 110 then RouteRow311 else RouteRow312))) else (if i.val <
    115 then (if i.val < 113 then (if i.val < 112 then RouteRow313 else RouteRow315) else (if
    i.val < 114 then RouteRow327 else RouteRow329)) else (if i.val < 117 then (if i.val < 116
    then RouteRow330 else RouteRow335) else (if i.val < 118 then RouteRow336 else
    RouteRow338)))))))

/-- Read the route to a representative from a base row and column. -/
def rowRoute (a : Fin 119) (j : Fin 339) : Route 2 :=
  ((routeRows a)[j.val - (bases a).val]?).getD default

private theorem rowAt (a : Fin 119) (j : Fin 339)
    (index : ℕ) (row : Array (Route 2)) (h : bases a ≤ j)
    (valid : index ≤ j.val →
      gluingEither (present := flagsPresent) (blockIndex index, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (row[j.val - index]?.getD default)).keys) (bound : index < 339)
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

theorem rowKeys_eq (a : Fin 119) (j : Fin 339) (h : bases a ≤ j) :
    gluingEither (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  fin_cases a
  · exact rowAt _ _ 0 _ h (RouteRow000Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 2 _ h (RouteRow002Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 6 _ h (RouteRow006Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 7 _ h (RouteRow007Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 8 _ h (RouteRow008Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 11 _ h (RouteRow011Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 12 _ h (RouteRow012Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 13 _ h (RouteRow013Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 14 _ h (RouteRow014Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 15 _ h (RouteRow015Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 18 _ h (RouteRow018Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 19 _ h (RouteRow019Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 20 _ h (RouteRow020Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 21 _ h (RouteRow021Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 37 _ h (RouteRow037Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 39 _ h (RouteRow039Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 40 _ h (RouteRow040Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 45 _ h (RouteRow045Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 46 _ h (RouteRow046Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 47 _ h (RouteRow047Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 48 _ h (RouteRow048Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 49 _ h (RouteRow049Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 50 _ h (RouteRow050Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 51 _ h (RouteRow051Valid j) (by decide) (by checked_rfl) (by checked_rfl)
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
  · exact rowAt _ _ 79 _ h (RouteRow079Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 80 _ h (RouteRow080Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 81 _ h (RouteRow081Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 82 _ h (RouteRow082Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 87 _ h (RouteRow087Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 88 _ h (RouteRow088Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 132 _ h (RouteRow132Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 134 _ h (RouteRow134Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 138 _ h (RouteRow138Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 139 _ h (RouteRow139Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 141 _ h (RouteRow141Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 143 _ h (RouteRow143Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 144 _ h (RouteRow144Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 145 _ h (RouteRow145Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 147 _ h (RouteRow147Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 148 _ h (RouteRow148Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 149 _ h (RouteRow149Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 161 _ h (RouteRow161Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 163 _ h (RouteRow163Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 164 _ h (RouteRow164Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 169 _ h (RouteRow169Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 170 _ h (RouteRow170Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 172 _ h (RouteRow172Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 173 _ h (RouteRow173Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 176 _ h (RouteRow176Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 177 _ h (RouteRow177Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 184 _ h (RouteRow184Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 185 _ h (RouteRow185Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 186 _ h (RouteRow186Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 187 _ h (RouteRow187Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 189 _ h (RouteRow189Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 190 _ h (RouteRow190Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 191 _ h (RouteRow191Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 193 _ h (RouteRow193Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 194 _ h (RouteRow194Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 195 _ h (RouteRow195Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 205 _ h (RouteRow205Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 207 _ h (RouteRow207Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 208 _ h (RouteRow208Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 213 _ h (RouteRow213Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 214 _ h (RouteRow214Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 215 _ h (RouteRow215Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 216 _ h (RouteRow216Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 217 _ h (RouteRow217Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 221 _ h (RouteRow221Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 222 _ h (RouteRow222Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 223 _ h (RouteRow223Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 224 _ h (RouteRow224Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 225 _ h (RouteRow225Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 226 _ h (RouteRow226Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 227 _ h (RouteRow227Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 228 _ h (RouteRow228Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 229 _ h (RouteRow229Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 230 _ h (RouteRow230Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 231 _ h (RouteRow231Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 232 _ h (RouteRow232Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 233 _ h (RouteRow233Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 244 _ h (RouteRow244Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 245 _ h (RouteRow245Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 246 _ h (RouteRow246Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 247 _ h (RouteRow247Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 252 _ h (RouteRow252Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 253 _ h (RouteRow253Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 254 _ h (RouteRow254Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 295 _ h (RouteRow295Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 297 _ h (RouteRow297Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 301 _ h (RouteRow301Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 302 _ h (RouteRow302Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 304 _ h (RouteRow304Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 305 _ h (RouteRow305Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 307 _ h (RouteRow307Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 308 _ h (RouteRow308Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 309 _ h (RouteRow309Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 311 _ h (RouteRow311Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 312 _ h (RouteRow312Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 313 _ h (RouteRow313Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 315 _ h (RouteRow315Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 327 _ h (RouteRow327Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 329 _ h (RouteRow329Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 330 _ h (RouteRow330Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 335 _ h (RouteRow335Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 336 _ h (RouteRow336Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 338 _ h (RouteRow338Valid j) (by decide) (by checked_rfl) (by checked_rfl)

/-- Apply the first row route's actions to the specified column position. -/
def firstColumn (i j : Fin 339) : Fin 339 :=
  (sizedRun flagsSize actions (firstRoute i).2 j j).2


/-- Evaluate the same action on a column using its already verified packed images. -/
def fastColumn (i j : Fin 339) : Fin 339 :=
  ⟨(runPacked 339 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 339,
    Nat.mod_lt _ (by decide)⟩

theorem fastColumn_eq (i j : Fin 339) : fastColumn i j = firstColumn i j := by
  apply Fin.ext
  change (runPacked 339 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 339 =
    (sizedRun flagsSize actions (firstRoute i).2 j j).2.val
  exact runPacked_column_eq_sized flagsSize actions packedImages imageTable imageTable_eq
    packedImages_eq (firstRoute i).2 j j

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 339) : Route 2 :=
  if firstBase i ≤ firstBase j then rowRoute (firstRoute i).1 (fastColumn i j)
  else rowRoute (firstRoute j).1 (fastColumn j i)

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 339) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)).keys

theorem firstCell_keys (i j : Fin 339) (h : firstBase i ≤ firstBase j) :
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

theorem keys_eq (i j : Fin 339) (_h : i ≤ j) :
    gluingEither (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm)
      (keys i j) := by
  by_cases h : firstBase i ≤ firstBase j
  · simpa only [keys, routeAt, fastColumn_eq, ite_eq_left h] using firstCell_keys i j h
  · have hs := firstCell_keys j i (le_of_not_ge h)
    simpa only [keys, routeAt, fastColumn_eq, ite_eq_right h] using (gluingEither_swap _ _ _).mpr hs

end EN.Certificate.ReplayFlagActions.Block346
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block346 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block346

open EN.Certificate.ReplayGluingRows.Block346 (flagsSize)



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block346.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block346.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block346.keys (i.cast flagsSize)
    (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block346.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) := by
  have checked := EN.Certificate.ReplayFlagActions.Block346.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- Read the checked rational entry at indices of the block's flag list. -/
noncomputable def matrixAtFlags (i j : Fin block.flags.size) : ℚ :=
  EN.Certificate.ReplaySquareRows.Block346.matrixQ (i.cast flagsSize) (j.cast flagsSize)

theorem matrixAtFlags_eq (i j : Fin block.flags.size) :
    matrixAtFlags i j = replaySquareCoefficient block i.val j.val :=
  VerifiedFlagAction.matrixAtFlags_eq_of_size flagsSize
    EN.Certificate.ReplaySquareRows.Block346.matrixQ
    (replaySquareCoefficient block) EN.Certificate.ReplaySquareRows.Block346.matrixQ_eq i j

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
    replayBlockTerms ReplaySquareRows.Block346.matrixQ
      (reflectUpperKeys ReplayFlagActions.Block346.keys) :=
  VerifiedFlagAction.replayBlockTerms_cast flagsSize
    ReplaySquareRows.Block346.matrixQ
    ReplayFlagActions.Block346.keys

theorem termSlice_numeric (start count : ℕ) (h : start + count ≤ 339) :
    termSlice start count (flagsSize.symm ▸ h) =
      replayBlockTermsSlice ReplaySquareRows.Block346.matrixQ (reflectUpperKeys
        ReplayFlagActions.Block346.keys) start count h :=
  VerifiedFlagAction.replayBlockTermsSlice_cast flagsSize
    ReplaySquareRows.Block346.matrixQ
    ReplayFlagActions.Block346.keys start count h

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


end EN.Certificate.ReplayVerifiedBlock.Block346
end
end
