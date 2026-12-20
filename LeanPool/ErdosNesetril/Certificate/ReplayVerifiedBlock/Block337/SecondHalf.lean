/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.FirstHalf

public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block337.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericPackedRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan326337
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherGluing
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitPairRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block337Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates

/-! Check a group of gluing witnesses for block 337. -/

@[expose] public section
section
section
noncomputable section
end
end


/- EN.Certificate.ReplayFlagActions.Block337.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block337



open EN.Certificate.ReplayGluingRows.Block337 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 265) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 265) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 0, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 265 := @Nat.sub_lt_sub_right j.val 265 0 h j.isLt
  let k : Fin 265 := ⟨j.val - 0, hj⟩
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
theorem RouteRow001Valid (j : Fin 265) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 1, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 264 := @Nat.sub_lt_sub_right j.val 265 1 h j.isLt
  let k : Fin 264 := ⟨j.val - 1, hj⟩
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
theorem RouteRow002Valid (j : Fin 265) (h : 2 ≤ j.val) :
    let route := (RouteRow002[j.val - 2]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 2, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 2 < 263 := @Nat.sub_lt_sub_right j.val 265 2 h j.isLt
  let k : Fin 263 := ⟨j.val - 2, hj⟩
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
theorem RouteRow004Valid (j : Fin 265) (h : 4 ≤ j.val) :
    let route := (RouteRow004[j.val - 4]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 4, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 4 < 261 := @Nat.sub_lt_sub_right j.val 265 4 h j.isLt
  let k : Fin 261 := ⟨j.val - 4, hj⟩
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
theorem RouteRow005Valid (j : Fin 265) (h : 5 ≤ j.val) :
    let route := (RouteRow005[j.val - 5]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 5, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 5 < 260 := @Nat.sub_lt_sub_right j.val 265 5 h j.isLt
  let k : Fin 260 := ⟨j.val - 5, hj⟩
  have he : 5 + (j.val - 5) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow005OK k
  unfold RouteRow005Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow005[j.val - 5]?.getD default)
    (packedImage 1 RouteRow005Reversals (j.val - 5) == 1)
    (blockIndex 5, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 5 (by decide)] using hk)
theorem RouteRow006Valid (j : Fin 265) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 6, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 259 := @Nat.sub_lt_sub_right j.val 265 6 h j.isLt
  let k : Fin 259 := ⟨j.val - 6, hj⟩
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
theorem RouteRow007Valid (j : Fin 265) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 7, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 258 := @Nat.sub_lt_sub_right j.val 265 7 h j.isLt
  let k : Fin 258 := ⟨j.val - 7, hj⟩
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
theorem RouteRow008Valid (j : Fin 265) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 8, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 257 := @Nat.sub_lt_sub_right j.val 265 8 h j.isLt
  let k : Fin 257 := ⟨j.val - 8, hj⟩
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
theorem RouteRow009Valid (j : Fin 265) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 9, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 9 < 256 := @Nat.sub_lt_sub_right j.val 265 9 h j.isLt
  let k : Fin 256 := ⟨j.val - 9, hj⟩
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
theorem RouteRow010Valid (j : Fin 265) (h : 10 ≤ j.val) :
    let route := (RouteRow010[j.val - 10]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 10, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 10 < 255 := @Nat.sub_lt_sub_right j.val 265 10 h j.isLt
  let k : Fin 255 := ⟨j.val - 10, hj⟩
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
theorem RouteRow011Valid (j : Fin 265) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 11, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 254 := @Nat.sub_lt_sub_right j.val 265 11 h j.isLt
  let k : Fin 254 := ⟨j.val - 11, hj⟩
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
theorem RouteRow014Valid (j : Fin 265) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 14, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 251 := @Nat.sub_lt_sub_right j.val 265 14 h j.isLt
  let k : Fin 251 := ⟨j.val - 14, hj⟩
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
theorem RouteRow015Valid (j : Fin 265) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 15, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 250 := @Nat.sub_lt_sub_right j.val 265 15 h j.isLt
  let k : Fin 250 := ⟨j.val - 15, hj⟩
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
theorem RouteRow016Valid (j : Fin 265) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 16, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 249 := @Nat.sub_lt_sub_right j.val 265 16 h j.isLt
  let k : Fin 249 := ⟨j.val - 16, hj⟩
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
theorem RouteRow017Valid (j : Fin 265) (h : 17 ≤ j.val) :
    let route := (RouteRow017[j.val - 17]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 17, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 17 < 248 := @Nat.sub_lt_sub_right j.val 265 17 h j.isLt
  let k : Fin 248 := ⟨j.val - 17, hj⟩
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
theorem RouteRow018Valid (j : Fin 265) (h : 18 ≤ j.val) :
    let route := (RouteRow018[j.val - 18]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 18, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 18 < 247 := @Nat.sub_lt_sub_right j.val 265 18 h j.isLt
  let k : Fin 247 := ⟨j.val - 18, hj⟩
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
theorem RouteRow019Valid (j : Fin 265) (h : 19 ≤ j.val) :
    let route := (RouteRow019[j.val - 19]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 19, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 19 < 246 := @Nat.sub_lt_sub_right j.val 265 19 h j.isLt
  let k : Fin 246 := ⟨j.val - 19, hj⟩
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
theorem RouteRow020Valid (j : Fin 265) (h : 20 ≤ j.val) :
    let route := (RouteRow020[j.val - 20]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 20, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 20 < 245 := @Nat.sub_lt_sub_right j.val 265 20 h j.isLt
  let k : Fin 245 := ⟨j.val - 20, hj⟩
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
theorem RouteRow021Valid (j : Fin 265) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 21, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 244 := @Nat.sub_lt_sub_right j.val 265 21 h j.isLt
  let k : Fin 244 := ⟨j.val - 21, hj⟩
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
theorem RouteRow024Valid (j : Fin 265) (h : 24 ≤ j.val) :
    let route := (RouteRow024[j.val - 24]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 24, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 24 < 241 := @Nat.sub_lt_sub_right j.val 265 24 h j.isLt
  let k : Fin 241 := ⟨j.val - 24, hj⟩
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
theorem RouteRow025Valid (j : Fin 265) (h : 25 ≤ j.val) :
    let route := (RouteRow025[j.val - 25]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 25, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 25 < 240 := @Nat.sub_lt_sub_right j.val 265 25 h j.isLt
  let k : Fin 240 := ⟨j.val - 25, hj⟩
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
theorem RouteRow026Valid (j : Fin 265) (h : 26 ≤ j.val) :
    let route := (RouteRow026[j.val - 26]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 26, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 26 < 239 := @Nat.sub_lt_sub_right j.val 265 26 h j.isLt
  let k : Fin 239 := ⟨j.val - 26, hj⟩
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
theorem RouteRow027Valid (j : Fin 265) (h : 27 ≤ j.val) :
    let route := (RouteRow027[j.val - 27]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 27, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 27 < 238 := @Nat.sub_lt_sub_right j.val 265 27 h j.isLt
  let k : Fin 238 := ⟨j.val - 27, hj⟩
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
theorem RouteRow028Valid (j : Fin 265) (h : 28 ≤ j.val) :
    let route := (RouteRow028[j.val - 28]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 28, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 28 < 237 := @Nat.sub_lt_sub_right j.val 265 28 h j.isLt
  let k : Fin 237 := ⟨j.val - 28, hj⟩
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
theorem RouteRow029Valid (j : Fin 265) (h : 29 ≤ j.val) :
    let route := (RouteRow029[j.val - 29]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 29, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 29 < 236 := @Nat.sub_lt_sub_right j.val 265 29 h j.isLt
  let k : Fin 236 := ⟨j.val - 29, hj⟩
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
theorem RouteRow030Valid (j : Fin 265) (h : 30 ≤ j.val) :
    let route := (RouteRow030[j.val - 30]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 30, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 30 < 235 := @Nat.sub_lt_sub_right j.val 265 30 h j.isLt
  let k : Fin 235 := ⟨j.val - 30, hj⟩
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
theorem RouteRow032Valid (j : Fin 265) (h : 32 ≤ j.val) :
    let route := (RouteRow032[j.val - 32]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 32, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 32 < 233 := @Nat.sub_lt_sub_right j.val 265 32 h j.isLt
  let k : Fin 233 := ⟨j.val - 32, hj⟩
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
theorem RouteRow033Valid (j : Fin 265) (h : 33 ≤ j.val) :
    let route := (RouteRow033[j.val - 33]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 33, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 33 < 232 := @Nat.sub_lt_sub_right j.val 265 33 h j.isLt
  let k : Fin 232 := ⟨j.val - 33, hj⟩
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
theorem RouteRow034Valid (j : Fin 265) (h : 34 ≤ j.val) :
    let route := (RouteRow034[j.val - 34]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 34, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 34 < 231 := @Nat.sub_lt_sub_right j.val 265 34 h j.isLt
  let k : Fin 231 := ⟨j.val - 34, hj⟩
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
theorem RouteRow035Valid (j : Fin 265) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 35, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 230 := @Nat.sub_lt_sub_right j.val 265 35 h j.isLt
  let k : Fin 230 := ⟨j.val - 35, hj⟩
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
theorem RouteRow036Valid (j : Fin 265) (h : 36 ≤ j.val) :
    let route := (RouteRow036[j.val - 36]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 36, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 36 < 229 := @Nat.sub_lt_sub_right j.val 265 36 h j.isLt
  let k : Fin 229 := ⟨j.val - 36, hj⟩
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
theorem RouteRow037Valid (j : Fin 265) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 37, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 228 := @Nat.sub_lt_sub_right j.val 265 37 h j.isLt
  let k : Fin 228 := ⟨j.val - 37, hj⟩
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
theorem RouteRow038Valid (j : Fin 265) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 38, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 227 := @Nat.sub_lt_sub_right j.val 265 38 h j.isLt
  let k : Fin 227 := ⟨j.val - 38, hj⟩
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
theorem RouteRow039Valid (j : Fin 265) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 39, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 226 := @Nat.sub_lt_sub_right j.val 265 39 h j.isLt
  let k : Fin 226 := ⟨j.val - 39, hj⟩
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
theorem RouteRow040Valid (j : Fin 265) (h : 40 ≤ j.val) :
    let route := (RouteRow040[j.val - 40]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 40, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 40 < 225 := @Nat.sub_lt_sub_right j.val 265 40 h j.isLt
  let k : Fin 225 := ⟨j.val - 40, hj⟩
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
theorem RouteRow041Valid (j : Fin 265) (h : 41 ≤ j.val) :
    let route := (RouteRow041[j.val - 41]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 41, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 41 < 224 := @Nat.sub_lt_sub_right j.val 265 41 h j.isLt
  let k : Fin 224 := ⟨j.val - 41, hj⟩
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
theorem RouteRow042Valid (j : Fin 265) (h : 42 ≤ j.val) :
    let route := (RouteRow042[j.val - 42]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 42, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 42 < 223 := @Nat.sub_lt_sub_right j.val 265 42 h j.isLt
  let k : Fin 223 := ⟨j.val - 42, hj⟩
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
theorem RouteRow043Valid (j : Fin 265) (h : 43 ≤ j.val) :
    let route := (RouteRow043[j.val - 43]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 43, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 43 < 222 := @Nat.sub_lt_sub_right j.val 265 43 h j.isLt
  let k : Fin 222 := ⟨j.val - 43, hj⟩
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
theorem RouteRow044Valid (j : Fin 265) (h : 44 ≤ j.val) :
    let route := (RouteRow044[j.val - 44]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 44, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 44 < 221 := @Nat.sub_lt_sub_right j.val 265 44 h j.isLt
  let k : Fin 221 := ⟨j.val - 44, hj⟩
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
theorem RouteRow045Valid (j : Fin 265) (h : 45 ≤ j.val) :
    let route := (RouteRow045[j.val - 45]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 45, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 45 < 220 := @Nat.sub_lt_sub_right j.val 265 45 h j.isLt
  let k : Fin 220 := ⟨j.val - 45, hj⟩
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
theorem RouteRow046Valid (j : Fin 265) (h : 46 ≤ j.val) :
    let route := (RouteRow046[j.val - 46]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 46, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 46 < 219 := @Nat.sub_lt_sub_right j.val 265 46 h j.isLt
  let k : Fin 219 := ⟨j.val - 46, hj⟩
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
theorem RouteRow047Valid (j : Fin 265) (h : 47 ≤ j.val) :
    let route := (RouteRow047[j.val - 47]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 47, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 47 < 218 := @Nat.sub_lt_sub_right j.val 265 47 h j.isLt
  let k : Fin 218 := ⟨j.val - 47, hj⟩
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
theorem RouteRow048Valid (j : Fin 265) (h : 48 ≤ j.val) :
    let route := (RouteRow048[j.val - 48]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 48, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 48 < 217 := @Nat.sub_lt_sub_right j.val 265 48 h j.isLt
  let k : Fin 217 := ⟨j.val - 48, hj⟩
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
theorem RouteRow049Valid (j : Fin 265) (h : 49 ≤ j.val) :
    let route := (RouteRow049[j.val - 49]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 49, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 49 < 216 := @Nat.sub_lt_sub_right j.val 265 49 h j.isLt
  let k : Fin 216 := ⟨j.val - 49, hj⟩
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
theorem RouteRow050Valid (j : Fin 265) (h : 50 ≤ j.val) :
    let route := (RouteRow050[j.val - 50]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 50, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 50 < 215 := @Nat.sub_lt_sub_right j.val 265 50 h j.isLt
  let k : Fin 215 := ⟨j.val - 50, hj⟩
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
theorem RouteRow051Valid (j : Fin 265) (h : 51 ≤ j.val) :
    let route := (RouteRow051[j.val - 51]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 51, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 51 < 214 := @Nat.sub_lt_sub_right j.val 265 51 h j.isLt
  let k : Fin 214 := ⟨j.val - 51, hj⟩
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
theorem RouteRow052Valid (j : Fin 265) (h : 52 ≤ j.val) :
    let route := (RouteRow052[j.val - 52]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 52, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 52 < 213 := @Nat.sub_lt_sub_right j.val 265 52 h j.isLt
  let k : Fin 213 := ⟨j.val - 52, hj⟩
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
theorem RouteRow053Valid (j : Fin 265) (h : 53 ≤ j.val) :
    let route := (RouteRow053[j.val - 53]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 53, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 53 < 212 := @Nat.sub_lt_sub_right j.val 265 53 h j.isLt
  let k : Fin 212 := ⟨j.val - 53, hj⟩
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
theorem RouteRow054Valid (j : Fin 265) (h : 54 ≤ j.val) :
    let route := (RouteRow054[j.val - 54]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 54, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 54 < 211 := @Nat.sub_lt_sub_right j.val 265 54 h j.isLt
  let k : Fin 211 := ⟨j.val - 54, hj⟩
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
theorem RouteRow055Valid (j : Fin 265) (h : 55 ≤ j.val) :
    let route := (RouteRow055[j.val - 55]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 55, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 55 < 210 := @Nat.sub_lt_sub_right j.val 265 55 h j.isLt
  let k : Fin 210 := ⟨j.val - 55, hj⟩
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
theorem RouteRow056Valid (j : Fin 265) (h : 56 ≤ j.val) :
    let route := (RouteRow056[j.val - 56]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 56, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 56 < 209 := @Nat.sub_lt_sub_right j.val 265 56 h j.isLt
  let k : Fin 209 := ⟨j.val - 56, hj⟩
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
theorem RouteRow057Valid (j : Fin 265) (h : 57 ≤ j.val) :
    let route := (RouteRow057[j.val - 57]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 57, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 57 < 208 := @Nat.sub_lt_sub_right j.val 265 57 h j.isLt
  let k : Fin 208 := ⟨j.val - 57, hj⟩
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
theorem RouteRow058Valid (j : Fin 265) (h : 58 ≤ j.val) :
    let route := (RouteRow058[j.val - 58]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 58, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 58 < 207 := @Nat.sub_lt_sub_right j.val 265 58 h j.isLt
  let k : Fin 207 := ⟨j.val - 58, hj⟩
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
theorem RouteRow059Valid (j : Fin 265) (h : 59 ≤ j.val) :
    let route := (RouteRow059[j.val - 59]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 59, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 59 < 206 := @Nat.sub_lt_sub_right j.val 265 59 h j.isLt
  let k : Fin 206 := ⟨j.val - 59, hj⟩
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
theorem RouteRow060Valid (j : Fin 265) (h : 60 ≤ j.val) :
    let route := (RouteRow060[j.val - 60]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 60, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 60 < 205 := @Nat.sub_lt_sub_right j.val 265 60 h j.isLt
  let k : Fin 205 := ⟨j.val - 60, hj⟩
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
theorem RouteRow061Valid (j : Fin 265) (h : 61 ≤ j.val) :
    let route := (RouteRow061[j.val - 61]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 61, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 61 < 204 := @Nat.sub_lt_sub_right j.val 265 61 h j.isLt
  let k : Fin 204 := ⟨j.val - 61, hj⟩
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
theorem RouteRow062Valid (j : Fin 265) (h : 62 ≤ j.val) :
    let route := (RouteRow062[j.val - 62]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 62, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 62 < 203 := @Nat.sub_lt_sub_right j.val 265 62 h j.isLt
  let k : Fin 203 := ⟨j.val - 62, hj⟩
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
theorem RouteRow063Valid (j : Fin 265) (h : 63 ≤ j.val) :
    let route := (RouteRow063[j.val - 63]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 63, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 63 < 202 := @Nat.sub_lt_sub_right j.val 265 63 h j.isLt
  let k : Fin 202 := ⟨j.val - 63, hj⟩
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
theorem RouteRow064Valid (j : Fin 265) (h : 64 ≤ j.val) :
    let route := (RouteRow064[j.val - 64]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 64, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 64 < 201 := @Nat.sub_lt_sub_right j.val 265 64 h j.isLt
  let k : Fin 201 := ⟨j.val - 64, hj⟩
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
theorem RouteRow065Valid (j : Fin 265) (h : 65 ≤ j.val) :
    let route := (RouteRow065[j.val - 65]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 65, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 65 < 200 := @Nat.sub_lt_sub_right j.val 265 65 h j.isLt
  let k : Fin 200 := ⟨j.val - 65, hj⟩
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
theorem RouteRow066Valid (j : Fin 265) (h : 66 ≤ j.val) :
    let route := (RouteRow066[j.val - 66]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 66, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 66 < 199 := @Nat.sub_lt_sub_right j.val 265 66 h j.isLt
  let k : Fin 199 := ⟨j.val - 66, hj⟩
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
theorem RouteRow100Valid (j : Fin 265) (h : 100 ≤ j.val) :
    let route := (RouteRow100[j.val - 100]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 100, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 100 < 165 := @Nat.sub_lt_sub_right j.val 265 100 h j.isLt
  let k : Fin 165 := ⟨j.val - 100, hj⟩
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
theorem RouteRow101Valid (j : Fin 265) (h : 101 ≤ j.val) :
    let route := (RouteRow101[j.val - 101]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 101, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 101 < 164 := @Nat.sub_lt_sub_right j.val 265 101 h j.isLt
  let k : Fin 164 := ⟨j.val - 101, hj⟩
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
theorem RouteRow102Valid (j : Fin 265) (h : 102 ≤ j.val) :
    let route := (RouteRow102[j.val - 102]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 102, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 102 < 163 := @Nat.sub_lt_sub_right j.val 265 102 h j.isLt
  let k : Fin 163 := ⟨j.val - 102, hj⟩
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
theorem RouteRow104Valid (j : Fin 265) (h : 104 ≤ j.val) :
    let route := (RouteRow104[j.val - 104]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 104, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 104 < 161 := @Nat.sub_lt_sub_right j.val 265 104 h j.isLt
  let k : Fin 161 := ⟨j.val - 104, hj⟩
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
theorem RouteRow105Valid (j : Fin 265) (h : 105 ≤ j.val) :
    let route := (RouteRow105[j.val - 105]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 105, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 105 < 160 := @Nat.sub_lt_sub_right j.val 265 105 h j.isLt
  let k : Fin 160 := ⟨j.val - 105, hj⟩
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
theorem RouteRow107Valid (j : Fin 265) (h : 107 ≤ j.val) :
    let route := (RouteRow107[j.val - 107]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 107, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 107 < 158 := @Nat.sub_lt_sub_right j.val 265 107 h j.isLt
  let k : Fin 158 := ⟨j.val - 107, hj⟩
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
theorem RouteRow108Valid (j : Fin 265) (h : 108 ≤ j.val) :
    let route := (RouteRow108[j.val - 108]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 108, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 108 < 157 := @Nat.sub_lt_sub_right j.val 265 108 h j.isLt
  let k : Fin 157 := ⟨j.val - 108, hj⟩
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
theorem RouteRow109Valid (j : Fin 265) (h : 109 ≤ j.val) :
    let route := (RouteRow109[j.val - 109]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 109, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 109 < 156 := @Nat.sub_lt_sub_right j.val 265 109 h j.isLt
  let k : Fin 156 := ⟨j.val - 109, hj⟩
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
theorem RouteRow110Valid (j : Fin 265) (h : 110 ≤ j.val) :
    let route := (RouteRow110[j.val - 110]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 110, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 110 < 155 := @Nat.sub_lt_sub_right j.val 265 110 h j.isLt
  let k : Fin 155 := ⟨j.val - 110, hj⟩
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
theorem RouteRow112Valid (j : Fin 265) (h : 112 ≤ j.val) :
    let route := (RouteRow112[j.val - 112]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 112, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 112 < 153 := @Nat.sub_lt_sub_right j.val 265 112 h j.isLt
  let k : Fin 153 := ⟨j.val - 112, hj⟩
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
theorem RouteRow113Valid (j : Fin 265) (h : 113 ≤ j.val) :
    let route := (RouteRow113[j.val - 113]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 113, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 113 < 152 := @Nat.sub_lt_sub_right j.val 265 113 h j.isLt
  let k : Fin 152 := ⟨j.val - 113, hj⟩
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
theorem RouteRow115Valid (j : Fin 265) (h : 115 ≤ j.val) :
    let route := (RouteRow115[j.val - 115]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 115, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 115 < 150 := @Nat.sub_lt_sub_right j.val 265 115 h j.isLt
  let k : Fin 150 := ⟨j.val - 115, hj⟩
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
theorem RouteRow116Valid (j : Fin 265) (h : 116 ≤ j.val) :
    let route := (RouteRow116[j.val - 116]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 116, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 116 < 149 := @Nat.sub_lt_sub_right j.val 265 116 h j.isLt
  let k : Fin 149 := ⟨j.val - 116, hj⟩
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
theorem RouteRow117Valid (j : Fin 265) (h : 117 ≤ j.val) :
    let route := (RouteRow117[j.val - 117]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 117, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 117 < 148 := @Nat.sub_lt_sub_right j.val 265 117 h j.isLt
  let k : Fin 148 := ⟨j.val - 117, hj⟩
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
theorem RouteRow119Valid (j : Fin 265) (h : 119 ≤ j.val) :
    let route := (RouteRow119[j.val - 119]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 119, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 119 < 146 := @Nat.sub_lt_sub_right j.val 265 119 h j.isLt
  let k : Fin 146 := ⟨j.val - 119, hj⟩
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
theorem RouteRow120Valid (j : Fin 265) (h : 120 ≤ j.val) :
    let route := (RouteRow120[j.val - 120]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 120, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 120 < 145 := @Nat.sub_lt_sub_right j.val 265 120 h j.isLt
  let k : Fin 145 := ⟨j.val - 120, hj⟩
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
theorem RouteRow121Valid (j : Fin 265) (h : 121 ≤ j.val) :
    let route := (RouteRow121[j.val - 121]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 121, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 121 < 144 := @Nat.sub_lt_sub_right j.val 265 121 h j.isLt
  let k : Fin 144 := ⟨j.val - 121, hj⟩
  have he : 121 + (j.val - 121) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow121OK k
  unfold RouteRow121Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow121[j.val - 121]?.getD default)
    (packedImage 1 RouteRow121Reversals (j.val - 121) == 1)
    (blockIndex 121, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 121 (by decide)] using hk)
theorem RouteRow123Valid (j : Fin 265) (h : 123 ≤ j.val) :
    let route := (RouteRow123[j.val - 123]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 123, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 123 < 142 := @Nat.sub_lt_sub_right j.val 265 123 h j.isLt
  let k : Fin 142 := ⟨j.val - 123, hj⟩
  have he : 123 + (j.val - 123) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow123OK k
  unfold RouteRow123Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow123[j.val - 123]?.getD default)
    (packedImage 1 RouteRow123Reversals (j.val - 123) == 1)
    (blockIndex 123, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 123 (by decide)] using hk)
theorem RouteRow124Valid (j : Fin 265) (h : 124 ≤ j.val) :
    let route := (RouteRow124[j.val - 124]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 124, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 124 < 141 := @Nat.sub_lt_sub_right j.val 265 124 h j.isLt
  let k : Fin 141 := ⟨j.val - 124, hj⟩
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
theorem RouteRow125Valid (j : Fin 265) (h : 125 ≤ j.val) :
    let route := (RouteRow125[j.val - 125]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 125, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 125 < 140 := @Nat.sub_lt_sub_right j.val 265 125 h j.isLt
  let k : Fin 140 := ⟨j.val - 125, hj⟩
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
theorem RouteRow126Valid (j : Fin 265) (h : 126 ≤ j.val) :
    let route := (RouteRow126[j.val - 126]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 126, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 126 < 139 := @Nat.sub_lt_sub_right j.val 265 126 h j.isLt
  let k : Fin 139 := ⟨j.val - 126, hj⟩
  have he : 126 + (j.val - 126) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow126OK k
  unfold RouteRow126Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow126[j.val - 126]?.getD default)
    (packedImage 1 RouteRow126Reversals (j.val - 126) == 1)
    (blockIndex 126, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 126 (by decide)] using hk)
theorem RouteRow128Valid (j : Fin 265) (h : 128 ≤ j.val) :
    let route := (RouteRow128[j.val - 128]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 128, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 128 < 137 := @Nat.sub_lt_sub_right j.val 265 128 h j.isLt
  let k : Fin 137 := ⟨j.val - 128, hj⟩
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
theorem RouteRow129Valid (j : Fin 265) (h : 129 ≤ j.val) :
    let route := (RouteRow129[j.val - 129]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 129, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 129 < 136 := @Nat.sub_lt_sub_right j.val 265 129 h j.isLt
  let k : Fin 136 := ⟨j.val - 129, hj⟩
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
theorem RouteRow130Valid (j : Fin 265) (h : 130 ≤ j.val) :
    let route := (RouteRow130[j.val - 130]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 130, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 130 < 135 := @Nat.sub_lt_sub_right j.val 265 130 h j.isLt
  let k : Fin 135 := ⟨j.val - 130, hj⟩
  have he : 130 + (j.val - 130) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow130OK k
  unfold RouteRow130Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow130[j.val - 130]?.getD default)
    (packedImage 1 RouteRow130Reversals (j.val - 130) == 1)
    (blockIndex 130, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 130 (by decide)] using hk)
theorem RouteRow132Valid (j : Fin 265) (h : 132 ≤ j.val) :
    let route := (RouteRow132[j.val - 132]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 132, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 132 < 133 := @Nat.sub_lt_sub_right j.val 265 132 h j.isLt
  let k : Fin 133 := ⟨j.val - 132, hj⟩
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
theorem RouteRow133Valid (j : Fin 265) (h : 133 ≤ j.val) :
    let route := (RouteRow133[j.val - 133]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 133, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 133 < 132 := @Nat.sub_lt_sub_right j.val 265 133 h j.isLt
  let k : Fin 132 := ⟨j.val - 133, hj⟩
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
theorem RouteRow134Valid (j : Fin 265) (h : 134 ≤ j.val) :
    let route := (RouteRow134[j.val - 134]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 134, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 134 < 131 := @Nat.sub_lt_sub_right j.val 265 134 h j.isLt
  let k : Fin 131 := ⟨j.val - 134, hj⟩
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
theorem RouteRow135Valid (j : Fin 265) (h : 135 ≤ j.val) :
    let route := (RouteRow135[j.val - 135]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 135, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 135 < 130 := @Nat.sub_lt_sub_right j.val 265 135 h j.isLt
  let k : Fin 130 := ⟨j.val - 135, hj⟩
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
theorem RouteRow136Valid (j : Fin 265) (h : 136 ≤ j.val) :
    let route := (RouteRow136[j.val - 136]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 136, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 136 < 129 := @Nat.sub_lt_sub_right j.val 265 136 h j.isLt
  let k : Fin 129 := ⟨j.val - 136, hj⟩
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
theorem RouteRow137Valid (j : Fin 265) (h : 137 ≤ j.val) :
    let route := (RouteRow137[j.val - 137]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 137, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 137 < 128 := @Nat.sub_lt_sub_right j.val 265 137 h j.isLt
  let k : Fin 128 := ⟨j.val - 137, hj⟩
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
theorem RouteRow140Valid (j : Fin 265) (h : 140 ≤ j.val) :
    let route := (RouteRow140[j.val - 140]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 140, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 140 < 125 := @Nat.sub_lt_sub_right j.val 265 140 h j.isLt
  let k : Fin 125 := ⟨j.val - 140, hj⟩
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
theorem RouteRow141Valid (j : Fin 265) (h : 141 ≤ j.val) :
    let route := (RouteRow141[j.val - 141]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 141, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 141 < 124 := @Nat.sub_lt_sub_right j.val 265 141 h j.isLt
  let k : Fin 124 := ⟨j.val - 141, hj⟩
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
theorem RouteRow142Valid (j : Fin 265) (h : 142 ≤ j.val) :
    let route := (RouteRow142[j.val - 142]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 142, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 142 < 123 := @Nat.sub_lt_sub_right j.val 265 142 h j.isLt
  let k : Fin 123 := ⟨j.val - 142, hj⟩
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
theorem RouteRow143Valid (j : Fin 265) (h : 143 ≤ j.val) :
    let route := (RouteRow143[j.val - 143]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 143, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 143 < 122 := @Nat.sub_lt_sub_right j.val 265 143 h j.isLt
  let k : Fin 122 := ⟨j.val - 143, hj⟩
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
theorem RouteRow144Valid (j : Fin 265) (h : 144 ≤ j.val) :
    let route := (RouteRow144[j.val - 144]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 144, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 144 < 121 := @Nat.sub_lt_sub_right j.val 265 144 h j.isLt
  let k : Fin 121 := ⟨j.val - 144, hj⟩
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
theorem RouteRow145Valid (j : Fin 265) (h : 145 ≤ j.val) :
    let route := (RouteRow145[j.val - 145]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 145, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 145 < 120 := @Nat.sub_lt_sub_right j.val 265 145 h j.isLt
  let k : Fin 120 := ⟨j.val - 145, hj⟩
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
theorem RouteRow146Valid (j : Fin 265) (h : 146 ≤ j.val) :
    let route := (RouteRow146[j.val - 146]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 146, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 146 < 119 := @Nat.sub_lt_sub_right j.val 265 146 h j.isLt
  let k : Fin 119 := ⟨j.val - 146, hj⟩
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
theorem RouteRow148Valid (j : Fin 265) (h : 148 ≤ j.val) :
    let route := (RouteRow148[j.val - 148]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 148, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 148 < 117 := @Nat.sub_lt_sub_right j.val 265 148 h j.isLt
  let k : Fin 117 := ⟨j.val - 148, hj⟩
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
theorem RouteRow149Valid (j : Fin 265) (h : 149 ≤ j.val) :
    let route := (RouteRow149[j.val - 149]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 149, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 149 < 116 := @Nat.sub_lt_sub_right j.val 265 149 h j.isLt
  let k : Fin 116 := ⟨j.val - 149, hj⟩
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
theorem RouteRow150Valid (j : Fin 265) (h : 150 ≤ j.val) :
    let route := (RouteRow150[j.val - 150]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 150, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 150 < 115 := @Nat.sub_lt_sub_right j.val 265 150 h j.isLt
  let k : Fin 115 := ⟨j.val - 150, hj⟩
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
theorem RouteRow151Valid (j : Fin 265) (h : 151 ≤ j.val) :
    let route := (RouteRow151[j.val - 151]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 151, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 151 < 114 := @Nat.sub_lt_sub_right j.val 265 151 h j.isLt
  let k : Fin 114 := ⟨j.val - 151, hj⟩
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
theorem RouteRow152Valid (j : Fin 265) (h : 152 ≤ j.val) :
    let route := (RouteRow152[j.val - 152]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 152, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 152 < 113 := @Nat.sub_lt_sub_right j.val 265 152 h j.isLt
  let k : Fin 113 := ⟨j.val - 152, hj⟩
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
theorem RouteRow154Valid (j : Fin 265) (h : 154 ≤ j.val) :
    let route := (RouteRow154[j.val - 154]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 154, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 154 < 111 := @Nat.sub_lt_sub_right j.val 265 154 h j.isLt
  let k : Fin 111 := ⟨j.val - 154, hj⟩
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
theorem RouteRow155Valid (j : Fin 265) (h : 155 ≤ j.val) :
    let route := (RouteRow155[j.val - 155]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 155, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 155 < 110 := @Nat.sub_lt_sub_right j.val 265 155 h j.isLt
  let k : Fin 110 := ⟨j.val - 155, hj⟩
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
theorem RouteRow156Valid (j : Fin 265) (h : 156 ≤ j.val) :
    let route := (RouteRow156[j.val - 156]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 156, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 156 < 109 := @Nat.sub_lt_sub_right j.val 265 156 h j.isLt
  let k : Fin 109 := ⟨j.val - 156, hj⟩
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
theorem RouteRow157Valid (j : Fin 265) (h : 157 ≤ j.val) :
    let route := (RouteRow157[j.val - 157]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 157, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 157 < 108 := @Nat.sub_lt_sub_right j.val 265 157 h j.isLt
  let k : Fin 108 := ⟨j.val - 157, hj⟩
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
theorem RouteRow158Valid (j : Fin 265) (h : 158 ≤ j.val) :
    let route := (RouteRow158[j.val - 158]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 158, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 158 < 107 := @Nat.sub_lt_sub_right j.val 265 158 h j.isLt
  let k : Fin 107 := ⟨j.val - 158, hj⟩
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
theorem RouteRow159Valid (j : Fin 265) (h : 159 ≤ j.val) :
    let route := (RouteRow159[j.val - 159]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 159, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 159 < 106 := @Nat.sub_lt_sub_right j.val 265 159 h j.isLt
  let k : Fin 106 := ⟨j.val - 159, hj⟩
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
theorem RouteRow160Valid (j : Fin 265) (h : 160 ≤ j.val) :
    let route := (RouteRow160[j.val - 160]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 160, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 160 < 105 := @Nat.sub_lt_sub_right j.val 265 160 h j.isLt
  let k : Fin 105 := ⟨j.val - 160, hj⟩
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
theorem RouteRow162Valid (j : Fin 265) (h : 162 ≤ j.val) :
    let route := (RouteRow162[j.val - 162]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 162, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 162 < 103 := @Nat.sub_lt_sub_right j.val 265 162 h j.isLt
  let k : Fin 103 := ⟨j.val - 162, hj⟩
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
theorem RouteRow163Valid (j : Fin 265) (h : 163 ≤ j.val) :
    let route := (RouteRow163[j.val - 163]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 163, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 163 < 102 := @Nat.sub_lt_sub_right j.val 265 163 h j.isLt
  let k : Fin 102 := ⟨j.val - 163, hj⟩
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
theorem RouteRow164Valid (j : Fin 265) (h : 164 ≤ j.val) :
    let route := (RouteRow164[j.val - 164]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 164, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 164 < 101 := @Nat.sub_lt_sub_right j.val 265 164 h j.isLt
  let k : Fin 101 := ⟨j.val - 164, hj⟩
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
theorem RouteRow165Valid (j : Fin 265) (h : 165 ≤ j.val) :
    let route := (RouteRow165[j.val - 165]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 165, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 165 < 100 := @Nat.sub_lt_sub_right j.val 265 165 h j.isLt
  let k : Fin 100 := ⟨j.val - 165, hj⟩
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
theorem RouteRow166Valid (j : Fin 265) (h : 166 ≤ j.val) :
    let route := (RouteRow166[j.val - 166]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 166, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 166 < 99 := @Nat.sub_lt_sub_right j.val 265 166 h j.isLt
  let k : Fin 99 := ⟨j.val - 166, hj⟩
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
theorem RouteRow167Valid (j : Fin 265) (h : 167 ≤ j.val) :
    let route := (RouteRow167[j.val - 167]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 167, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 167 < 98 := @Nat.sub_lt_sub_right j.val 265 167 h j.isLt
  let k : Fin 98 := ⟨j.val - 167, hj⟩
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
theorem RouteRow168Valid (j : Fin 265) (h : 168 ≤ j.val) :
    let route := (RouteRow168[j.val - 168]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 168, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 168 < 97 := @Nat.sub_lt_sub_right j.val 265 168 h j.isLt
  let k : Fin 97 := ⟨j.val - 168, hj⟩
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
theorem RouteRow169Valid (j : Fin 265) (h : 169 ≤ j.val) :
    let route := (RouteRow169[j.val - 169]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 169, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 169 < 96 := @Nat.sub_lt_sub_right j.val 265 169 h j.isLt
  let k : Fin 96 := ⟨j.val - 169, hj⟩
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
theorem RouteRow170Valid (j : Fin 265) (h : 170 ≤ j.val) :
    let route := (RouteRow170[j.val - 170]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 170, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 170 < 95 := @Nat.sub_lt_sub_right j.val 265 170 h j.isLt
  let k : Fin 95 := ⟨j.val - 170, hj⟩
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
theorem RouteRow171Valid (j : Fin 265) (h : 171 ≤ j.val) :
    let route := (RouteRow171[j.val - 171]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 171, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 171 < 94 := @Nat.sub_lt_sub_right j.val 265 171 h j.isLt
  let k : Fin 94 := ⟨j.val - 171, hj⟩
  have he : 171 + (j.val - 171) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow171OK k
  unfold RouteRow171Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow171[j.val - 171]?.getD default)
    (packedImage 1 RouteRow171Reversals (j.val - 171) == 1)
    (blockIndex 171, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 171 (by decide)] using hk)
theorem RouteRow172Valid (j : Fin 265) (h : 172 ≤ j.val) :
    let route := (RouteRow172[j.val - 172]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 172, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 172 < 93 := @Nat.sub_lt_sub_right j.val 265 172 h j.isLt
  let k : Fin 93 := ⟨j.val - 172, hj⟩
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
theorem RouteRow173Valid (j : Fin 265) (h : 173 ≤ j.val) :
    let route := (RouteRow173[j.val - 173]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 173, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 173 < 92 := @Nat.sub_lt_sub_right j.val 265 173 h j.isLt
  let k : Fin 92 := ⟨j.val - 173, hj⟩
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
theorem RouteRow174Valid (j : Fin 265) (h : 174 ≤ j.val) :
    let route := (RouteRow174[j.val - 174]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 174, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 174 < 91 := @Nat.sub_lt_sub_right j.val 265 174 h j.isLt
  let k : Fin 91 := ⟨j.val - 174, hj⟩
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
theorem RouteRow175Valid (j : Fin 265) (h : 175 ≤ j.val) :
    let route := (RouteRow175[j.val - 175]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 175, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 175 < 90 := @Nat.sub_lt_sub_right j.val 265 175 h j.isLt
  let k : Fin 90 := ⟨j.val - 175, hj⟩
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
theorem RouteRow176Valid (j : Fin 265) (h : 176 ≤ j.val) :
    let route := (RouteRow176[j.val - 176]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 176, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 176 < 89 := @Nat.sub_lt_sub_right j.val 265 176 h j.isLt
  let k : Fin 89 := ⟨j.val - 176, hj⟩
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
theorem RouteRow177Valid (j : Fin 265) (h : 177 ≤ j.val) :
    let route := (RouteRow177[j.val - 177]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 177, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 177 < 88 := @Nat.sub_lt_sub_right j.val 265 177 h j.isLt
  let k : Fin 88 := ⟨j.val - 177, hj⟩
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
theorem RouteRow178Valid (j : Fin 265) (h : 178 ≤ j.val) :
    let route := (RouteRow178[j.val - 178]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 178, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 178 < 87 := @Nat.sub_lt_sub_right j.val 265 178 h j.isLt
  let k : Fin 87 := ⟨j.val - 178, hj⟩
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
theorem RouteRow179Valid (j : Fin 265) (h : 179 ≤ j.val) :
    let route := (RouteRow179[j.val - 179]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 179, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 179 < 86 := @Nat.sub_lt_sub_right j.val 265 179 h j.isLt
  let k : Fin 86 := ⟨j.val - 179, hj⟩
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
theorem RouteRow180Valid (j : Fin 265) (h : 180 ≤ j.val) :
    let route := (RouteRow180[j.val - 180]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 180, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 180 < 85 := @Nat.sub_lt_sub_right j.val 265 180 h j.isLt
  let k : Fin 85 := ⟨j.val - 180, hj⟩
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
theorem RouteRow181Valid (j : Fin 265) (h : 181 ≤ j.val) :
    let route := (RouteRow181[j.val - 181]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 181, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 181 < 84 := @Nat.sub_lt_sub_right j.val 265 181 h j.isLt
  let k : Fin 84 := ⟨j.val - 181, hj⟩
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
theorem RouteRow182Valid (j : Fin 265) (h : 182 ≤ j.val) :
    let route := (RouteRow182[j.val - 182]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 182, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 182 < 83 := @Nat.sub_lt_sub_right j.val 265 182 h j.isLt
  let k : Fin 83 := ⟨j.val - 182, hj⟩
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
theorem RouteRow183Valid (j : Fin 265) (h : 183 ≤ j.val) :
    let route := (RouteRow183[j.val - 183]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 183, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 183 < 82 := @Nat.sub_lt_sub_right j.val 265 183 h j.isLt
  let k : Fin 82 := ⟨j.val - 183, hj⟩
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
theorem RouteRow184Valid (j : Fin 265) (h : 184 ≤ j.val) :
    let route := (RouteRow184[j.val - 184]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 184, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 184 < 81 := @Nat.sub_lt_sub_right j.val 265 184 h j.isLt
  let k : Fin 81 := ⟨j.val - 184, hj⟩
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
theorem RouteRow185Valid (j : Fin 265) (h : 185 ≤ j.val) :
    let route := (RouteRow185[j.val - 185]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 185, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 185 < 80 := @Nat.sub_lt_sub_right j.val 265 185 h j.isLt
  let k : Fin 80 := ⟨j.val - 185, hj⟩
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
theorem RouteRow186Valid (j : Fin 265) (h : 186 ≤ j.val) :
    let route := (RouteRow186[j.val - 186]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 186, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 186 < 79 := @Nat.sub_lt_sub_right j.val 265 186 h j.isLt
  let k : Fin 79 := ⟨j.val - 186, hj⟩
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
theorem RouteRow187Valid (j : Fin 265) (h : 187 ≤ j.val) :
    let route := (RouteRow187[j.val - 187]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 187, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 187 < 78 := @Nat.sub_lt_sub_right j.val 265 187 h j.isLt
  let k : Fin 78 := ⟨j.val - 187, hj⟩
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
theorem RouteRow188Valid (j : Fin 265) (h : 188 ≤ j.val) :
    let route := (RouteRow188[j.val - 188]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 188, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 188 < 77 := @Nat.sub_lt_sub_right j.val 265 188 h j.isLt
  let k : Fin 77 := ⟨j.val - 188, hj⟩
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
theorem RouteRow189Valid (j : Fin 265) (h : 189 ≤ j.val) :
    let route := (RouteRow189[j.val - 189]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 189, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 189 < 76 := @Nat.sub_lt_sub_right j.val 265 189 h j.isLt
  let k : Fin 76 := ⟨j.val - 189, hj⟩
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
theorem RouteRow190Valid (j : Fin 265) (h : 190 ≤ j.val) :
    let route := (RouteRow190[j.val - 190]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 190, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 190 < 75 := @Nat.sub_lt_sub_right j.val 265 190 h j.isLt
  let k : Fin 75 := ⟨j.val - 190, hj⟩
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
theorem RouteRow191Valid (j : Fin 265) (h : 191 ≤ j.val) :
    let route := (RouteRow191[j.val - 191]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 191, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 191 < 74 := @Nat.sub_lt_sub_right j.val 265 191 h j.isLt
  let k : Fin 74 := ⟨j.val - 191, hj⟩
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
theorem RouteRow192Valid (j : Fin 265) (h : 192 ≤ j.val) :
    let route := (RouteRow192[j.val - 192]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 192, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 192 < 73 := @Nat.sub_lt_sub_right j.val 265 192 h j.isLt
  let k : Fin 73 := ⟨j.val - 192, hj⟩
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
theorem RouteRow193Valid (j : Fin 265) (h : 193 ≤ j.val) :
    let route := (RouteRow193[j.val - 193]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 193, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 193 < 72 := @Nat.sub_lt_sub_right j.val 265 193 h j.isLt
  let k : Fin 72 := ⟨j.val - 193, hj⟩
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
theorem RouteRow194Valid (j : Fin 265) (h : 194 ≤ j.val) :
    let route := (RouteRow194[j.val - 194]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 194, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 194 < 71 := @Nat.sub_lt_sub_right j.val 265 194 h j.isLt
  let k : Fin 71 := ⟨j.val - 194, hj⟩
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
theorem RouteRow195Valid (j : Fin 265) (h : 195 ≤ j.val) :
    let route := (RouteRow195[j.val - 195]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 195, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 195 < 70 := @Nat.sub_lt_sub_right j.val 265 195 h j.isLt
  let k : Fin 70 := ⟨j.val - 195, hj⟩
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
theorem RouteRow196Valid (j : Fin 265) (h : 196 ≤ j.val) :
    let route := (RouteRow196[j.val - 196]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 196, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 196 < 69 := @Nat.sub_lt_sub_right j.val 265 196 h j.isLt
  let k : Fin 69 := ⟨j.val - 196, hj⟩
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
theorem RouteRow229Valid (j : Fin 265) (h : 229 ≤ j.val) :
    let route := (RouteRow229[j.val - 229]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 229, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 229 < 36 := @Nat.sub_lt_sub_right j.val 265 229 h j.isLt
  let k : Fin 36 := ⟨j.val - 229, hj⟩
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
theorem RouteRow230Valid (j : Fin 265) (h : 230 ≤ j.val) :
    let route := (RouteRow230[j.val - 230]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 230, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 230 < 35 := @Nat.sub_lt_sub_right j.val 265 230 h j.isLt
  let k : Fin 35 := ⟨j.val - 230, hj⟩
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
theorem RouteRow231Valid (j : Fin 265) (h : 231 ≤ j.val) :
    let route := (RouteRow231[j.val - 231]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 231, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 231 < 34 := @Nat.sub_lt_sub_right j.val 265 231 h j.isLt
  let k : Fin 34 := ⟨j.val - 231, hj⟩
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
theorem RouteRow233Valid (j : Fin 265) (h : 233 ≤ j.val) :
    let route := (RouteRow233[j.val - 233]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 233, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 233 < 32 := @Nat.sub_lt_sub_right j.val 265 233 h j.isLt
  let k : Fin 32 := ⟨j.val - 233, hj⟩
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
theorem RouteRow234Valid (j : Fin 265) (h : 234 ≤ j.val) :
    let route := (RouteRow234[j.val - 234]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 234, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 234 < 31 := @Nat.sub_lt_sub_right j.val 265 234 h j.isLt
  let k : Fin 31 := ⟨j.val - 234, hj⟩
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
theorem RouteRow236Valid (j : Fin 265) (h : 236 ≤ j.val) :
    let route := (RouteRow236[j.val - 236]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 236, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 236 < 29 := @Nat.sub_lt_sub_right j.val 265 236 h j.isLt
  let k : Fin 29 := ⟨j.val - 236, hj⟩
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
theorem RouteRow237Valid (j : Fin 265) (h : 237 ≤ j.val) :
    let route := (RouteRow237[j.val - 237]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 237, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 237 < 28 := @Nat.sub_lt_sub_right j.val 265 237 h j.isLt
  let k : Fin 28 := ⟨j.val - 237, hj⟩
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
theorem RouteRow238Valid (j : Fin 265) (h : 238 ≤ j.val) :
    let route := (RouteRow238[j.val - 238]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 238, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 238 < 27 := @Nat.sub_lt_sub_right j.val 265 238 h j.isLt
  let k : Fin 27 := ⟨j.val - 238, hj⟩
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
theorem RouteRow239Valid (j : Fin 265) (h : 239 ≤ j.val) :
    let route := (RouteRow239[j.val - 239]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 239, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 239 < 26 := @Nat.sub_lt_sub_right j.val 265 239 h j.isLt
  let k : Fin 26 := ⟨j.val - 239, hj⟩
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
theorem RouteRow240Valid (j : Fin 265) (h : 240 ≤ j.val) :
    let route := (RouteRow240[j.val - 240]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 240, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 240 < 25 := @Nat.sub_lt_sub_right j.val 265 240 h j.isLt
  let k : Fin 25 := ⟨j.val - 240, hj⟩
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
theorem RouteRow242Valid (j : Fin 265) (h : 242 ≤ j.val) :
    let route := (RouteRow242[j.val - 242]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 242, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 242 < 23 := @Nat.sub_lt_sub_right j.val 265 242 h j.isLt
  let k : Fin 23 := ⟨j.val - 242, hj⟩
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
theorem RouteRow243Valid (j : Fin 265) (h : 243 ≤ j.val) :
    let route := (RouteRow243[j.val - 243]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 243, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 243 < 22 := @Nat.sub_lt_sub_right j.val 265 243 h j.isLt
  let k : Fin 22 := ⟨j.val - 243, hj⟩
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
theorem RouteRow245Valid (j : Fin 265) (h : 245 ≤ j.val) :
    let route := (RouteRow245[j.val - 245]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 245, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 245 < 20 := @Nat.sub_lt_sub_right j.val 265 245 h j.isLt
  let k : Fin 20 := ⟨j.val - 245, hj⟩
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
theorem RouteRow246Valid (j : Fin 265) (h : 246 ≤ j.val) :
    let route := (RouteRow246[j.val - 246]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 246, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 246 < 19 := @Nat.sub_lt_sub_right j.val 265 246 h j.isLt
  let k : Fin 19 := ⟨j.val - 246, hj⟩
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
theorem RouteRow247Valid (j : Fin 265) (h : 247 ≤ j.val) :
    let route := (RouteRow247[j.val - 247]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 247, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 247 < 18 := @Nat.sub_lt_sub_right j.val 265 247 h j.isLt
  let k : Fin 18 := ⟨j.val - 247, hj⟩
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
theorem RouteRow248Valid (j : Fin 265) (h : 248 ≤ j.val) :
    let route := (RouteRow248[j.val - 248]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 248, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 248 < 17 := @Nat.sub_lt_sub_right j.val 265 248 h j.isLt
  let k : Fin 17 := ⟨j.val - 248, hj⟩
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
theorem RouteRow250Valid (j : Fin 265) (h : 250 ≤ j.val) :
    let route := (RouteRow250[j.val - 250]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 250, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 250 < 15 := @Nat.sub_lt_sub_right j.val 265 250 h j.isLt
  let k : Fin 15 := ⟨j.val - 250, hj⟩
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
theorem RouteRow251Valid (j : Fin 265) (h : 251 ≤ j.val) :
    let route := (RouteRow251[j.val - 251]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 251, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 251 < 14 := @Nat.sub_lt_sub_right j.val 265 251 h j.isLt
  let k : Fin 14 := ⟨j.val - 251, hj⟩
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
theorem RouteRow252Valid (j : Fin 265) (h : 252 ≤ j.val) :
    let route := (RouteRow252[j.val - 252]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 252, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 252 < 13 := @Nat.sub_lt_sub_right j.val 265 252 h j.isLt
  let k : Fin 13 := ⟨j.val - 252, hj⟩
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
theorem RouteRow254Valid (j : Fin 265) (h : 254 ≤ j.val) :
    let route := (RouteRow254[j.val - 254]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 254, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 254 < 11 := @Nat.sub_lt_sub_right j.val 265 254 h j.isLt
  let k : Fin 11 := ⟨j.val - 254, hj⟩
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
theorem RouteRow255Valid (j : Fin 265) (h : 255 ≤ j.val) :
    let route := (RouteRow255[j.val - 255]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 255, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 255 < 10 := @Nat.sub_lt_sub_right j.val 265 255 h j.isLt
  let k : Fin 10 := ⟨j.val - 255, hj⟩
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
theorem RouteRow256Valid (j : Fin 265) (h : 256 ≤ j.val) :
    let route := (RouteRow256[j.val - 256]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 256, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 256 < 9 := @Nat.sub_lt_sub_right j.val 265 256 h j.isLt
  let k : Fin 9 := ⟨j.val - 256, hj⟩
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
theorem RouteRow257Valid (j : Fin 265) (h : 257 ≤ j.val) :
    let route := (RouteRow257[j.val - 257]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 257, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 257 < 8 := @Nat.sub_lt_sub_right j.val 265 257 h j.isLt
  let k : Fin 8 := ⟨j.val - 257, hj⟩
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
theorem RouteRow258Valid (j : Fin 265) (h : 258 ≤ j.val) :
    let route := (RouteRow258[j.val - 258]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 258, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 258 < 7 := @Nat.sub_lt_sub_right j.val 265 258 h j.isLt
  let k : Fin 7 := ⟨j.val - 258, hj⟩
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
theorem RouteRow260Valid (j : Fin 265) (h : 260 ≤ j.val) :
    let route := (RouteRow260[j.val - 260]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 260, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 260 < 5 := @Nat.sub_lt_sub_right j.val 265 260 h j.isLt
  let k : Fin 5 := ⟨j.val - 260, hj⟩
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
theorem RouteRow261Valid (j : Fin 265) (h : 261 ≤ j.val) :
    let route := (RouteRow261[j.val - 261]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 261, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 261 < 4 := @Nat.sub_lt_sub_right j.val 265 261 h j.isLt
  let k : Fin 4 := ⟨j.val - 261, hj⟩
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
theorem RouteRow262Valid (j : Fin 265) (h : 262 ≤ j.val) :
    let route := (RouteRow262[j.val - 262]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 262, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 262 < 3 := @Nat.sub_lt_sub_right j.val 265 262 h j.isLt
  let k : Fin 3 := ⟨j.val - 262, hj⟩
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
theorem RouteRow264Valid (j : Fin 265) (h : 264 ≤ j.val) :
    let route := (RouteRow264[j.val - 264]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 264, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 264 < 1 := @Nat.sub_lt_sub_right j.val 265 264 h j.isLt
  let k : Fin 1 := ⟨j.val - 264, hj⟩
  have he : 264 + (j.val - 264) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow264OK k
  unfold RouteRow264Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow264[j.val - 264]?.getD default)
    (packedImage 1 RouteRow264Reversals (j.val - 264) == 1)
    (blockIndex 264, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 264 (by decide)] using hk)

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 265) : Fin 173 × List (Fin 1) :=
  (if i.val < 132 then (if i.val < 66 then (if i.val < 33 then (if i.val < 16 then (if i.val < 8
    then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (0, []) else (1, [])) else (if
    i.val < 3 then (2, []) else (2, [0]))) else (if i.val < 6 then (if i.val < 5 then (3, [])
    else (4, [])) else (if i.val < 7 then (5, []) else (6, [])))) else (if i.val < 12 then (if
    i.val < 10 then (if i.val < 9 then (7, []) else (8, [])) else (if i.val < 11 then (9, [])
    else (10, []))) else (if i.val < 14 then (if i.val < 13 then (9, [0]) else (10, [0])) else
    (if i.val < 15 then (11, []) else (12, []))))) else (if i.val < 24 then (if i.val < 20 then
    (if i.val < 18 then (if i.val < 17 then (13, []) else (14, [])) else (if i.val < 19 then
    (15, []) else (16, []))) else (if i.val < 22 then (if i.val < 21 then (17, []) else (18, [
    ])) else (if i.val < 23 then (17, [0]) else (18, [0])))) else (if i.val < 28 then (if i.val
    < 26 then (if i.val < 25 then (19, []) else (20, [])) else (if i.val < 27 then (21, []) else
    (22, []))) else (if i.val < 30 then (if i.val < 29 then (23, []) else (24, [])) else (if
    i.val < 31 then (25, []) else (if i.val < 32 then (25, [0]) else (26, []))))))) else (if
    i.val < 49 then (if i.val < 41 then (if i.val < 37 then (if i.val < 35 then (if i.val < 34
    then (27, []) else (28, [])) else (if i.val < 36 then (29, []) else (30, []))) else (if
    i.val < 39 then (if i.val < 38 then (31, []) else (32, [])) else (if i.val < 40 then (33, [
    ]) else (34, [])))) else (if i.val < 45 then (if i.val < 43 then (if i.val < 42 then (35, [
    ]) else (36, [])) else (if i.val < 44 then (37, []) else (38, []))) else (if i.val < 47 then
    (if i.val < 46 then (39, []) else (40, [])) else (if i.val < 48 then (41, []) else (42, [
    ]))))) else (if i.val < 57 then (if i.val < 53 then (if i.val < 51 then (if i.val < 50 then
    (43, []) else (44, [])) else (if i.val < 52 then (45, []) else (46, []))) else (if i.val <
    55 then (if i.val < 54 then (47, []) else (48, [])) else (if i.val < 56 then (49, []) else
    (50, [])))) else (if i.val < 61 then (if i.val < 59 then (if i.val < 58 then (51, []) else
    (52, [])) else (if i.val < 60 then (53, []) else (54, []))) else (if i.val < 63 then (if
    i.val < 62 then (55, []) else (56, [])) else (if i.val < 64 then (57, []) else (if i.val <
    65 then (58, []) else (59, [])))))))) else (if i.val < 99 then (if i.val < 82 then (if i.val
    < 74 then (if i.val < 70 then (if i.val < 68 then (if i.val < 67 then (60, []) else (28, [0
    ])) else (if i.val < 69 then (29, [0]) else (30, [0]))) else (if i.val < 72 then (if i.val <
    71 then (31, [0]) else (34, [0])) else (if i.val < 73 then (35, [0]) else (32, [0])))) else
    (if i.val < 78 then (if i.val < 76 then (if i.val < 75 then (33, [0]) else (36, [0])) else
    (if i.val < 77 then (37, [0]) else (38, [0]))) else (if i.val < 80 then (if i.val < 79 then
    (39, [0]) else (40, [0])) else (if i.val < 81 then (41, [0]) else (43, [0]))))) else (if
    i.val < 90 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then (42, [0]) else
    (44, [0])) else (if i.val < 85 then (45, [0]) else (46, [0]))) else (if i.val < 88 then (if
    i.val < 87 then (47, [0]) else (49, [0])) else (if i.val < 89 then (48, [0]) else (50, [0
    ])))) else (if i.val < 94 then (if i.val < 92 then (if i.val < 91 then (51, [0]) else (52, [
    0])) else (if i.val < 93 then (53, [0]) else (54, [0]))) else (if i.val < 96 then (if i.val
    < 95 then (55, [0]) else (57, [0])) else (if i.val < 97 then (56, [0]) else (if i.val < 98
    then (58, [0]) else (59, [0]))))))) else (if i.val < 115 then (if i.val < 107 then (if i.val
    < 103 then (if i.val < 101 then (if i.val < 100 then (60, [0]) else (61, [])) else (if i.val
    < 102 then (62, []) else (63, []))) else (if i.val < 105 then (if i.val < 104 then (63, [0])
    else (64, [])) else (if i.val < 106 then (65, []) else (65, [0])))) else (if i.val < 111
    then (if i.val < 109 then (if i.val < 108 then (66, []) else (67, [])) else (if i.val < 110
    then (68, []) else (69, []))) else (if i.val < 113 then (if i.val < 112 then (69, [0]) else
    (70, [])) else (if i.val < 114 then (71, []) else (71, [0]))))) else (if i.val < 123 then
    (if i.val < 119 then (if i.val < 117 then (if i.val < 116 then (72, []) else (73, [])) else
    (if i.val < 118 then (74, []) else (74, [0]))) else (if i.val < 121 then (if i.val < 120
    then (75, []) else (76, [])) else (if i.val < 122 then (77, []) else (77, [0])))) else (if
    i.val < 127 then (if i.val < 125 then (if i.val < 124 then (78, []) else (79, [])) else (if
    i.val < 126 then (80, []) else (81, []))) else (if i.val < 129 then (if i.val < 128 then
    (81, [0]) else (82, [])) else (if i.val < 130 then (83, []) else (if i.val < 131 then (84, [
    ]) else (84, [0]))))))))) else (if i.val < 198 then (if i.val < 165 then (if i.val < 148
    then (if i.val < 140 then (if i.val < 136 then (if i.val < 134 then (if i.val < 133 then
    (85, []) else (86, [])) else (if i.val < 135 then (87, []) else (88, []))) else (if i.val <
    138 then (if i.val < 137 then (89, []) else (90, [])) else (if i.val < 139 then (89, [0])
    else (90, [0])))) else (if i.val < 144 then (if i.val < 142 then (if i.val < 141 then (91, [
    ]) else (92, [])) else (if i.val < 143 then (93, []) else (94, []))) else (if i.val < 146
    then (if i.val < 145 then (95, []) else (96, [])) else (if i.val < 147 then (97, []) else
    (97, [0]))))) else (if i.val < 156 then (if i.val < 152 then (if i.val < 150 then (if i.val
    < 149 then (98, []) else (99, [])) else (if i.val < 151 then (100, []) else (101, []))) else
    (if i.val < 154 then (if i.val < 153 then (102, []) else (102, [0])) else (if i.val < 155
    then (103, []) else (104, [])))) else (if i.val < 160 then (if i.val < 158 then (if i.val <
    157 then (105, []) else (106, [])) else (if i.val < 159 then (107, []) else (108, []))) else
    (if i.val < 162 then (if i.val < 161 then (109, []) else (109, [0])) else (if i.val < 163
    then (110, []) else (if i.val < 164 then (111, []) else (112, []))))))) else (if i.val < 181
    then (if i.val < 173 then (if i.val < 169 then (if i.val < 167 then (if i.val < 166 then
    (113, []) else (114, [])) else (if i.val < 168 then (115, []) else (116, []))) else (if
    i.val < 171 then (if i.val < 170 then (117, []) else (118, [])) else (if i.val < 172 then
    (119, []) else (120, [])))) else (if i.val < 177 then (if i.val < 175 then (if i.val < 174
    then (121, []) else (122, [])) else (if i.val < 176 then (123, []) else (124, []))) else (if
    i.val < 179 then (if i.val < 178 then (125, []) else (126, [])) else (if i.val < 180 then
    (127, []) else (128, []))))) else (if i.val < 189 then (if i.val < 185 then (if i.val < 183
    then (if i.val < 182 then (129, []) else (130, [])) else (if i.val < 184 then (131, []) else
    (132, []))) else (if i.val < 187 then (if i.val < 186 then (133, []) else (134, [])) else
    (if i.val < 188 then (135, []) else (136, [])))) else (if i.val < 193 then (if i.val < 191
    then (if i.val < 190 then (137, []) else (138, [])) else (if i.val < 192 then (139, []) else
    (140, []))) else (if i.val < 195 then (if i.val < 194 then (141, []) else (142, [])) else
    (if i.val < 196 then (143, []) else (if i.val < 197 then (144, []) else (113, [0]))))))))
    else (if i.val < 231 then (if i.val < 214 then (if i.val < 206 then (if i.val < 202 then (if
    i.val < 200 then (if i.val < 199 then (114, [0]) else (116, [0])) else (if i.val < 201 then
    (115, [0]) else (117, [0]))) else (if i.val < 204 then (if i.val < 203 then (118, [0]) else
    (119, [0])) else (if i.val < 205 then (120, [0]) else (121, [0])))) else (if i.val < 210
    then (if i.val < 208 then (if i.val < 207 then (122, [0]) else (124, [0])) else (if i.val <
    209 then (123, [0]) else (125, [0]))) else (if i.val < 212 then (if i.val < 211 then (126, [
    0]) else (127, [0])) else (if i.val < 213 then (128, [0]) else (129, [0]))))) else (if i.val
    < 222 then (if i.val < 218 then (if i.val < 216 then (if i.val < 215 then (131, [0]) else
    (130, [0])) else (if i.val < 217 then (132, [0]) else (133, [0]))) else (if i.val < 220 then
    (if i.val < 219 then (134, [0]) else (135, [0])) else (if i.val < 221 then (136, [0]) else
    (137, [0])))) else (if i.val < 226 then (if i.val < 224 then (if i.val < 223 then (138, [0])
    else (140, [0])) else (if i.val < 225 then (139, [0]) else (141, [0]))) else (if i.val < 228
    then (if i.val < 227 then (142, [0]) else (143, [0])) else (if i.val < 229 then (144, [0])
    else (if i.val < 230 then (145, []) else (146, []))))))) else (if i.val < 248 then (if i.val
    < 239 then (if i.val < 235 then (if i.val < 233 then (if i.val < 232 then (147, []) else
    (147, [0])) else (if i.val < 234 then (148, []) else (149, []))) else (if i.val < 237 then
    (if i.val < 236 then (149, [0]) else (150, [])) else (if i.val < 238 then (151, []) else
    (152, [])))) else (if i.val < 243 then (if i.val < 241 then (if i.val < 240 then (153, [])
    else (154, [])) else (if i.val < 242 then (154, [0]) else (155, []))) else (if i.val < 245
    then (if i.val < 244 then (156, []) else (156, [0])) else (if i.val < 246 then (157, [])
    else (if i.val < 247 then (158, []) else (159, [])))))) else (if i.val < 256 then (if i.val
    < 252 then (if i.val < 250 then (if i.val < 249 then (160, []) else (160, [0])) else (if
    i.val < 251 then (161, []) else (162, []))) else (if i.val < 254 then (if i.val < 253 then
    (163, []) else (163, [0])) else (if i.val < 255 then (164, []) else (165, [])))) else (if
    i.val < 260 then (if i.val < 258 then (if i.val < 257 then (166, []) else (167, [])) else
    (if i.val < 259 then (168, []) else (168, [0]))) else (if i.val < 262 then (if i.val < 261
    then (169, []) else (170, [])) else (if i.val < 263 then (171, []) else (if i.val < 264 then
    (171, [0]) else (172, []))))))))))

local notation "baseIndex" => Fin.ofNat _

/-- The base flag positions from which row routes begin. -/
def bases (i : Fin 173) : Fin 265 :=
  (if i.val < 86 then (if i.val < 43 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5
    then (if i.val < 2 then (if i.val < 1 then baseIndex 0 else baseIndex 1) else (if i.val <
    3 then baseIndex 2 else (if i.val < 4 then baseIndex 4 else baseIndex 5))) else (if i.val
    < 7 then (if i.val < 6 then baseIndex 6 else baseIndex 7) else (if i.val < 8 then
    baseIndex 8 else (if i.val < 9 then baseIndex 9 else baseIndex 10)))) else (if i.val < 15
    then (if i.val < 12 then (if i.val < 11 then baseIndex 11 else baseIndex 14) else (if
    i.val < 13 then baseIndex 15 else (if i.val < 14 then baseIndex 16 else baseIndex 17)))
    else (if i.val < 18 then (if i.val < 16 then baseIndex 18 else (if i.val < 17 then
    baseIndex 19 else baseIndex 20)) else (if i.val < 19 then baseIndex 21 else (if i.val <
    20 then baseIndex 24 else baseIndex 25))))) else (if i.val < 32 then (if i.val < 26 then
    (if i.val < 23 then (if i.val < 22 then baseIndex 26 else baseIndex 27) else (if i.val <
    24 then baseIndex 28 else (if i.val < 25 then baseIndex 29 else baseIndex 30))) else (if
    i.val < 29 then (if i.val < 27 then baseIndex 32 else (if i.val < 28 then baseIndex 33
    else baseIndex 34)) else (if i.val < 30 then baseIndex 35 else (if i.val < 31 then
    baseIndex 36 else baseIndex 37)))) else (if i.val < 37 then (if i.val < 34 then (if i.val
    < 33 then baseIndex 38 else baseIndex 39) else (if i.val < 35 then baseIndex 40 else (if
    i.val < 36 then baseIndex 41 else baseIndex 42))) else (if i.val < 40 then (if i.val < 38
    then baseIndex 43 else (if i.val < 39 then baseIndex 44 else baseIndex 45)) else (if
    i.val < 41 then baseIndex 46 else (if i.val < 42 then baseIndex 47 else baseIndex
    48)))))) else (if i.val < 64 then (if i.val < 53 then (if i.val < 48 then (if i.val < 45
    then (if i.val < 44 then baseIndex 49 else baseIndex 50) else (if i.val < 46 then
    baseIndex 51 else (if i.val < 47 then baseIndex 52 else baseIndex 53))) else (if i.val <
    50 then (if i.val < 49 then baseIndex 54 else baseIndex 55) else (if i.val < 51 then
    baseIndex 56 else (if i.val < 52 then baseIndex 57 else baseIndex 58)))) else (if i.val <
    58 then (if i.val < 55 then (if i.val < 54 then baseIndex 59 else baseIndex 60) else (if
    i.val < 56 then baseIndex 61 else (if i.val < 57 then baseIndex 62 else baseIndex 63)))
    else (if i.val < 61 then (if i.val < 59 then baseIndex 64 else (if i.val < 60 then
    baseIndex 65 else baseIndex 66)) else (if i.val < 62 then baseIndex 100 else (if i.val <
    63 then baseIndex 101 else baseIndex 102))))) else (if i.val < 75 then (if i.val < 69 then
    (if i.val < 66 then (if i.val < 65 then baseIndex 104 else baseIndex 105) else (if i.val <
    67 then baseIndex 107 else (if i.val < 68 then baseIndex 108 else baseIndex 109))) else
    (if i.val < 72 then (if i.val < 70 then baseIndex 110 else (if i.val < 71 then baseIndex
    112 else baseIndex 113)) else (if i.val < 73 then baseIndex 115 else (if i.val < 74 then
    baseIndex 116 else baseIndex 117)))) else (if i.val < 80 then (if i.val < 77 then (if
    i.val < 76 then baseIndex 119 else baseIndex 120) else (if i.val < 78 then baseIndex 121
    else (if i.val < 79 then baseIndex 123 else baseIndex 124))) else (if i.val < 83 then (if
    i.val < 81 then baseIndex 125 else (if i.val < 82 then baseIndex 126 else baseIndex 128))
    else (if i.val < 84 then baseIndex 129 else (if i.val < 85 then baseIndex 130 else
    baseIndex 132))))))) else (if i.val < 129 then (if i.val < 107 then (if i.val < 96 then (if
    i.val < 91 then (if i.val < 88 then (if i.val < 87 then baseIndex 133 else baseIndex 134)
    else (if i.val < 89 then baseIndex 135 else (if i.val < 90 then baseIndex 136 else
    baseIndex 137))) else (if i.val < 93 then (if i.val < 92 then baseIndex 140 else
    baseIndex 141) else (if i.val < 94 then baseIndex 142 else (if i.val < 95 then baseIndex
    143 else baseIndex 144)))) else (if i.val < 101 then (if i.val < 98 then (if i.val < 97
    then baseIndex 145 else baseIndex 146) else (if i.val < 99 then baseIndex 148 else (if
    i.val < 100 then baseIndex 149 else baseIndex 150))) else (if i.val < 104 then (if i.val <
    102 then baseIndex 151 else (if i.val < 103 then baseIndex 152 else baseIndex 154)) else
    (if i.val < 105 then baseIndex 155 else (if i.val < 106 then baseIndex 156 else baseIndex
    157))))) else (if i.val < 118 then (if i.val < 112 then (if i.val < 109 then (if i.val < 108
    then baseIndex 158 else baseIndex 159) else (if i.val < 110 then baseIndex 160 else (if
    i.val < 111 then baseIndex 162 else baseIndex 163))) else (if i.val < 115 then (if i.val <
    113 then baseIndex 164 else (if i.val < 114 then baseIndex 165 else baseIndex 166)) else
    (if i.val < 116 then baseIndex 167 else (if i.val < 117 then baseIndex 168 else baseIndex
    169)))) else (if i.val < 123 then (if i.val < 120 then (if i.val < 119 then baseIndex 170
    else baseIndex 171) else (if i.val < 121 then baseIndex 172 else (if i.val < 122 then
    baseIndex 173 else baseIndex 174))) else (if i.val < 126 then (if i.val < 124 then
    baseIndex 175 else (if i.val < 125 then baseIndex 176 else baseIndex 177)) else (if i.val
    < 127 then baseIndex 178 else (if i.val < 128 then baseIndex 179 else baseIndex 180))))))
    else (if i.val < 151 then (if i.val < 140 then (if i.val < 134 then (if i.val < 131 then (if
    i.val < 130 then baseIndex 181 else baseIndex 182) else (if i.val < 132 then baseIndex
    183 else (if i.val < 133 then baseIndex 184 else baseIndex 185))) else (if i.val < 137
    then (if i.val < 135 then baseIndex 186 else (if i.val < 136 then baseIndex 187 else
    baseIndex 188)) else (if i.val < 138 then baseIndex 189 else (if i.val < 139 then
    baseIndex 190 else baseIndex 191)))) else (if i.val < 145 then (if i.val < 142 then (if
    i.val < 141 then baseIndex 192 else baseIndex 193) else (if i.val < 143 then baseIndex
    194 else (if i.val < 144 then baseIndex 195 else baseIndex 196))) else (if i.val < 148
    then (if i.val < 146 then baseIndex 229 else (if i.val < 147 then baseIndex 230 else
    baseIndex 231)) else (if i.val < 149 then baseIndex 233 else (if i.val < 150 then
    baseIndex 234 else baseIndex 236))))) else (if i.val < 162 then (if i.val < 156 then (if
    i.val < 153 then (if i.val < 152 then baseIndex 237 else baseIndex 238) else (if i.val <
    154 then baseIndex 239 else (if i.val < 155 then baseIndex 240 else baseIndex 242))) else
    (if i.val < 159 then (if i.val < 157 then baseIndex 243 else (if i.val < 158 then
    baseIndex 245 else baseIndex 246)) else (if i.val < 160 then baseIndex 247 else (if i.val
    < 161 then baseIndex 248 else baseIndex 250)))) else (if i.val < 167 then (if i.val < 164
    then (if i.val < 163 then baseIndex 251 else baseIndex 252) else (if i.val < 165 then
    baseIndex 254 else (if i.val < 166 then baseIndex 255 else baseIndex 256))) else (if
    i.val < 170 then (if i.val < 168 then baseIndex 257 else (if i.val < 169 then baseIndex
    258 else baseIndex 260)) else (if i.val < 171 then baseIndex 261 else (if i.val < 172 then
    baseIndex 262 else baseIndex 264))))))))

/-- The base flag position of the selected flag's row route. -/
def firstBase (i : Fin 265) : Fin 265 := bases (firstRoute i).1

/-- The validity condition for the selected row route's first flag. -/
abbrev firstClassCheck (i : Fin 265) : Prop :=
  (sizedRun flagsSize actions (firstRoute i).2 i i).1.val = (firstBase i).val ∧ firstBase i ≤ i ∧
    ∀ g, firstBase (sizedImage flagsSize actions g i) = firstBase i

theorem firstClassPart0 : ∀ i : Fin (indexSliceWidth 265 (0 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (0 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart1 : ∀ i : Fin (indexSliceWidth 265 (1 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (1 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart2 : ∀ i : Fin (indexSliceWidth 265 (2 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (2 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart3 : ∀ i : Fin (indexSliceWidth 265 (3 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (3 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart4 : ∀ i : Fin (indexSliceWidth 265 (4 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (4 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart5 : ∀ i : Fin (indexSliceWidth 265 (5 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (5 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart6 : ∀ i : Fin (indexSliceWidth 265 (6 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (6 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart7 : ∀ i : Fin (indexSliceWidth 265 (7 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (7 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart8 : ∀ i : Fin (indexSliceWidth 265 (8 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (8 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart9 : ∀ i : Fin (indexSliceWidth 265 (9 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (9 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart10 : ∀ i : Fin (indexSliceWidth 265 (10 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (10 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart11 : ∀ i : Fin (indexSliceWidth 265 (11 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (11 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart12 : ∀ i : Fin (indexSliceWidth 265 (12 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (12 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart13 : ∀ i : Fin (indexSliceWidth 265 (13 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (13 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart14 : ∀ i : Fin (indexSliceWidth 265 (14 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (14 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart15 : ∀ i : Fin (indexSliceWidth 265 (15 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (15 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart16 : ∀ i : Fin (indexSliceWidth 265 (16 : Fin ((265 + 15) / 16))),
    firstClassCheck (indexFromSlice (16 : Fin ((265 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel

theorem firstClassAll : ∀ i : Fin 265, firstClassCheck i := by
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

/-- The cell routes for the selected base flag positions. -/
def routeRows (i : Fin 173) : Array (Route 1) :=
  (if i.val < 86 then (if i.val < 43 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5
    then (if i.val < 2 then (if i.val < 1 then RouteRow000 else RouteRow001) else (if i.val < 3
    then RouteRow002 else (if i.val < 4 then RouteRow004 else RouteRow005))) else (if i.val < 7
    then (if i.val < 6 then RouteRow006 else RouteRow007) else (if i.val < 8 then RouteRow008
    else (if i.val < 9 then RouteRow009 else RouteRow010)))) else (if i.val < 15 then (if i.val
    < 12 then (if i.val < 11 then RouteRow011 else RouteRow014) else (if i.val < 13 then
    RouteRow015 else (if i.val < 14 then RouteRow016 else RouteRow017))) else (if i.val < 18
    then (if i.val < 16 then RouteRow018 else (if i.val < 17 then RouteRow019 else RouteRow020))
    else (if i.val < 19 then RouteRow021 else (if i.val < 20 then RouteRow024 else
    RouteRow025))))) else (if i.val < 32 then (if i.val < 26 then (if i.val < 23 then (if i.val
    < 22 then RouteRow026 else RouteRow027) else (if i.val < 24 then RouteRow028 else (if i.val
    < 25 then RouteRow029 else RouteRow030))) else (if i.val < 29 then (if i.val < 27 then
    RouteRow032 else (if i.val < 28 then RouteRow033 else RouteRow034)) else (if i.val < 30 then
    RouteRow035 else (if i.val < 31 then RouteRow036 else RouteRow037)))) else (if i.val < 37
    then (if i.val < 34 then (if i.val < 33 then RouteRow038 else RouteRow039) else (if i.val <
    35 then RouteRow040 else (if i.val < 36 then RouteRow041 else RouteRow042))) else (if i.val
    < 40 then (if i.val < 38 then RouteRow043 else (if i.val < 39 then RouteRow044 else
    RouteRow045)) else (if i.val < 41 then RouteRow046 else (if i.val < 42 then RouteRow047 else
    RouteRow048)))))) else (if i.val < 64 then (if i.val < 53 then (if i.val < 48 then (if i.val
    < 45 then (if i.val < 44 then RouteRow049 else RouteRow050) else (if i.val < 46 then
    RouteRow051 else (if i.val < 47 then RouteRow052 else RouteRow053))) else (if i.val < 50
    then (if i.val < 49 then RouteRow054 else RouteRow055) else (if i.val < 51 then RouteRow056
    else (if i.val < 52 then RouteRow057 else RouteRow058)))) else (if i.val < 58 then (if i.val
    < 55 then (if i.val < 54 then RouteRow059 else RouteRow060) else (if i.val < 56 then
    RouteRow061 else (if i.val < 57 then RouteRow062 else RouteRow063))) else (if i.val < 61
    then (if i.val < 59 then RouteRow064 else (if i.val < 60 then RouteRow065 else RouteRow066))
    else (if i.val < 62 then RouteRow100 else (if i.val < 63 then RouteRow101 else
    RouteRow102))))) else (if i.val < 75 then (if i.val < 69 then (if i.val < 66 then (if i.val
    < 65 then RouteRow104 else RouteRow105) else (if i.val < 67 then RouteRow107 else (if i.val
    < 68 then RouteRow108 else RouteRow109))) else (if i.val < 72 then (if i.val < 70 then
    RouteRow110 else (if i.val < 71 then RouteRow112 else RouteRow113)) else (if i.val < 73 then
    RouteRow115 else (if i.val < 74 then RouteRow116 else RouteRow117)))) else (if i.val < 80
    then (if i.val < 77 then (if i.val < 76 then RouteRow119 else RouteRow120) else (if i.val <
    78 then RouteRow121 else (if i.val < 79 then RouteRow123 else RouteRow124))) else (if i.val
    < 83 then (if i.val < 81 then RouteRow125 else (if i.val < 82 then RouteRow126 else
    RouteRow128)) else (if i.val < 84 then RouteRow129 else (if i.val < 85 then RouteRow130 else
    RouteRow132))))))) else (if i.val < 129 then (if i.val < 107 then (if i.val < 96 then (if
    i.val < 91 then (if i.val < 88 then (if i.val < 87 then RouteRow133 else RouteRow134) else
    (if i.val < 89 then RouteRow135 else (if i.val < 90 then RouteRow136 else RouteRow137)))
    else (if i.val < 93 then (if i.val < 92 then RouteRow140 else RouteRow141) else (if i.val <
    94 then RouteRow142 else (if i.val < 95 then RouteRow143 else RouteRow144)))) else (if i.val
    < 101 then (if i.val < 98 then (if i.val < 97 then RouteRow145 else RouteRow146) else (if
    i.val < 99 then RouteRow148 else (if i.val < 100 then RouteRow149 else RouteRow150))) else
    (if i.val < 104 then (if i.val < 102 then RouteRow151 else (if i.val < 103 then RouteRow152
    else RouteRow154)) else (if i.val < 105 then RouteRow155 else (if i.val < 106 then
    RouteRow156 else RouteRow157))))) else (if i.val < 118 then (if i.val < 112 then (if i.val <
    109 then (if i.val < 108 then RouteRow158 else RouteRow159) else (if i.val < 110 then
    RouteRow160 else (if i.val < 111 then RouteRow162 else RouteRow163))) else (if i.val < 115
    then (if i.val < 113 then RouteRow164 else (if i.val < 114 then RouteRow165 else
    RouteRow166)) else (if i.val < 116 then RouteRow167 else (if i.val < 117 then RouteRow168
    else RouteRow169)))) else (if i.val < 123 then (if i.val < 120 then (if i.val < 119 then
    RouteRow170 else RouteRow171) else (if i.val < 121 then RouteRow172 else (if i.val < 122
    then RouteRow173 else RouteRow174))) else (if i.val < 126 then (if i.val < 124 then
    RouteRow175 else (if i.val < 125 then RouteRow176 else RouteRow177)) else (if i.val < 127
    then RouteRow178 else (if i.val < 128 then RouteRow179 else RouteRow180)))))) else (if i.val
    < 151 then (if i.val < 140 then (if i.val < 134 then (if i.val < 131 then (if i.val < 130
    then RouteRow181 else RouteRow182) else (if i.val < 132 then RouteRow183 else (if i.val <
    133 then RouteRow184 else RouteRow185))) else (if i.val < 137 then (if i.val < 135 then
    RouteRow186 else (if i.val < 136 then RouteRow187 else RouteRow188)) else (if i.val < 138
    then RouteRow189 else (if i.val < 139 then RouteRow190 else RouteRow191)))) else (if i.val <
    145 then (if i.val < 142 then (if i.val < 141 then RouteRow192 else RouteRow193) else (if
    i.val < 143 then RouteRow194 else (if i.val < 144 then RouteRow195 else RouteRow196))) else
    (if i.val < 148 then (if i.val < 146 then RouteRow229 else (if i.val < 147 then RouteRow230
    else RouteRow231)) else (if i.val < 149 then RouteRow233 else (if i.val < 150 then
    RouteRow234 else RouteRow236))))) else (if i.val < 162 then (if i.val < 156 then (if i.val <
    153 then (if i.val < 152 then RouteRow237 else RouteRow238) else (if i.val < 154 then
    RouteRow239 else (if i.val < 155 then RouteRow240 else RouteRow242))) else (if i.val < 159
    then (if i.val < 157 then RouteRow243 else (if i.val < 158 then RouteRow245 else
    RouteRow246)) else (if i.val < 160 then RouteRow247 else (if i.val < 161 then RouteRow248
    else RouteRow250)))) else (if i.val < 167 then (if i.val < 164 then (if i.val < 163 then
    RouteRow251 else RouteRow252) else (if i.val < 165 then RouteRow254 else (if i.val < 166
    then RouteRow255 else RouteRow256))) else (if i.val < 170 then (if i.val < 168 then
    RouteRow257 else (if i.val < 169 then RouteRow258 else RouteRow260)) else (if i.val < 171
    then RouteRow261 else (if i.val < 172 then RouteRow262 else RouteRow264))))))))

/-- Read the route to a representative from a base row and column. -/
def rowRoute (a : Fin 173) (j : Fin 265) : Route 1 :=
  ((routeRows a)[j.val - (bases a).val]?).getD default

private theorem rowAt (a : Fin 173) (j : Fin 265)
    (index : ℕ) (row : Array (Route 1)) (h : bases a ≤ j)
    (valid : index ≤ j.val →
      gluingEither (present := flagsPresent) (blockIndex index, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (row[j.val - index]?.getD default)).keys) (bound : index < 265)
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

theorem rowKeys_eq (a : Fin 173) (j : Fin 265) (h : bases a ≤ j) :
    gluingEither (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  fin_cases a
  · exact rowAt _ _ 0 _ h (RouteRow000Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 1 _ h (RouteRow001Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 2 _ h (RouteRow002Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 4 _ h (RouteRow004Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 5 _ h (RouteRow005Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 6 _ h (RouteRow006Valid j) (by decide) (by checked_rfl) (by checked_rfl)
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
  · exact rowAt _ _ 19 _ h (RouteRow019Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 20 _ h (RouteRow020Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 21 _ h (RouteRow021Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 24 _ h (RouteRow024Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 25 _ h (RouteRow025Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 26 _ h (RouteRow026Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 27 _ h (RouteRow027Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 28 _ h (RouteRow028Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 29 _ h (RouteRow029Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 30 _ h (RouteRow030Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 32 _ h (RouteRow032Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 33 _ h (RouteRow033Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 34 _ h (RouteRow034Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 35 _ h (RouteRow035Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 36 _ h (RouteRow036Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 37 _ h (RouteRow037Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 38 _ h (RouteRow038Valid j) (by decide) (by checked_rfl) (by checked_rfl)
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
  · exact rowAt _ _ 100 _ h (RouteRow100Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 101 _ h (RouteRow101Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 102 _ h (RouteRow102Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 104 _ h (RouteRow104Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 105 _ h (RouteRow105Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 107 _ h (RouteRow107Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 108 _ h (RouteRow108Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 109 _ h (RouteRow109Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 110 _ h (RouteRow110Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 112 _ h (RouteRow112Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 113 _ h (RouteRow113Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 115 _ h (RouteRow115Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 116 _ h (RouteRow116Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 117 _ h (RouteRow117Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 119 _ h (RouteRow119Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 120 _ h (RouteRow120Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 121 _ h (RouteRow121Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 123 _ h (RouteRow123Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 124 _ h (RouteRow124Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 125 _ h (RouteRow125Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 126 _ h (RouteRow126Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 128 _ h (RouteRow128Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 129 _ h (RouteRow129Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 130 _ h (RouteRow130Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 132 _ h (RouteRow132Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 133 _ h (RouteRow133Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 134 _ h (RouteRow134Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 135 _ h (RouteRow135Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 136 _ h (RouteRow136Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 137 _ h (RouteRow137Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 140 _ h (RouteRow140Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 141 _ h (RouteRow141Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 142 _ h (RouteRow142Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 143 _ h (RouteRow143Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 144 _ h (RouteRow144Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 145 _ h (RouteRow145Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 146 _ h (RouteRow146Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 148 _ h (RouteRow148Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 149 _ h (RouteRow149Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 150 _ h (RouteRow150Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 151 _ h (RouteRow151Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 152 _ h (RouteRow152Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 154 _ h (RouteRow154Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 155 _ h (RouteRow155Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 156 _ h (RouteRow156Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 157 _ h (RouteRow157Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 158 _ h (RouteRow158Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 159 _ h (RouteRow159Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 160 _ h (RouteRow160Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 162 _ h (RouteRow162Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 163 _ h (RouteRow163Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 164 _ h (RouteRow164Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 165 _ h (RouteRow165Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 166 _ h (RouteRow166Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 167 _ h (RouteRow167Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 168 _ h (RouteRow168Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 169 _ h (RouteRow169Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 170 _ h (RouteRow170Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 171 _ h (RouteRow171Valid j) (by decide) (by checked_rfl) (by checked_rfl)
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
  · exact rowAt _ _ 190 _ h (RouteRow190Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 191 _ h (RouteRow191Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 192 _ h (RouteRow192Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 193 _ h (RouteRow193Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 194 _ h (RouteRow194Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 195 _ h (RouteRow195Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 196 _ h (RouteRow196Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 229 _ h (RouteRow229Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 230 _ h (RouteRow230Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 231 _ h (RouteRow231Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 233 _ h (RouteRow233Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 234 _ h (RouteRow234Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 236 _ h (RouteRow236Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 237 _ h (RouteRow237Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 238 _ h (RouteRow238Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 239 _ h (RouteRow239Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 240 _ h (RouteRow240Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 242 _ h (RouteRow242Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 243 _ h (RouteRow243Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 245 _ h (RouteRow245Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 246 _ h (RouteRow246Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 247 _ h (RouteRow247Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 248 _ h (RouteRow248Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 250 _ h (RouteRow250Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 251 _ h (RouteRow251Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 252 _ h (RouteRow252Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 254 _ h (RouteRow254Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 255 _ h (RouteRow255Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 256 _ h (RouteRow256Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 257 _ h (RouteRow257Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 258 _ h (RouteRow258Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 260 _ h (RouteRow260Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 261 _ h (RouteRow261Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 262 _ h (RouteRow262Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 264 _ h (RouteRow264Valid j) (by decide) (by checked_rfl) (by checked_rfl)

/-- Apply the first row route's actions to the specified column position. -/
def firstColumn (i j : Fin 265) : Fin 265 :=
  (sizedRun flagsSize actions (firstRoute i).2 j j).2


/-- Evaluate the same action on a column using its already verified packed images. -/
def fastColumn (i j : Fin 265) : Fin 265 :=
  ⟨(runPacked 265 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 265,
    Nat.mod_lt _ (by decide)⟩

theorem fastColumn_eq (i j : Fin 265) : fastColumn i j = firstColumn i j := by
  apply Fin.ext
  change (runPacked 265 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 265 =
    (sizedRun flagsSize actions (firstRoute i).2 j j).2.val
  exact runPacked_column_eq_sized flagsSize actions packedImages imageTable imageTable_eq
    packedImages_eq (firstRoute i).2 j j

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 265) : Route 1 :=
  if firstBase i ≤ firstBase j then rowRoute (firstRoute i).1 (fastColumn i j)
  else rowRoute (firstRoute j).1 (fastColumn j i)

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 265) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)).keys

theorem firstCell_keys (i j : Fin 265) (h : firstBase i ≤ firstBase j) :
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

theorem keys_eq (i j : Fin 265) (_h : i ≤ j) :
    gluingEither (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm)
      (keys i j) := by
  by_cases h : firstBase i ≤ firstBase j
  · simpa only [keys, routeAt, fastColumn_eq, ite_eq_left h] using firstCell_keys i j h
  · have hs := firstCell_keys j i (le_of_not_ge h)
    simpa only [keys, routeAt, fastColumn_eq, ite_eq_right h] using (gluingEither_swap _ _ _).mpr hs

end EN.Certificate.ReplayFlagActions.Block337
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block337 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block337

open EN.Certificate.ReplayGluingRows.Block337 (flagsSize)



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block337.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block337.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block337.keys (i.cast flagsSize)
    (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block337.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) := by
  have checked := EN.Certificate.ReplayFlagActions.Block337.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- Read the checked rational entry at indices of the block's flag list. -/
noncomputable def matrixAtFlags (i j : Fin block.flags.size) : ℚ :=
  EN.Certificate.ReplaySquareRows.Block337.matrixQ (i.cast flagsSize) (j.cast flagsSize)

theorem matrixAtFlags_eq (i j : Fin block.flags.size) :
    matrixAtFlags i j = replaySquareCoefficient block i.val j.val :=
  VerifiedFlagAction.matrixAtFlags_eq_of_size flagsSize
    EN.Certificate.ReplaySquareRows.Block337.matrixQ
    (replaySquareCoefficient block) EN.Certificate.ReplaySquareRows.Block337.matrixQ_eq i j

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
def termSlice (start count : ℕ) (h : start + count ≤ 265) : ReplayTerms :=
  replayBlockTermsSlice ReplaySquareRows.Block337.matrixQ (reflectUpperKeys
    ReplayFlagActions.Block337.keys) start count h

theorem terms_numeric : terms =
    replayBlockTerms ReplaySquareRows.Block337.matrixQ
      (reflectUpperKeys ReplayFlagActions.Block337.keys) :=
  VerifiedFlagAction.replayBlockTerms_cast flagsSize
    ReplaySquareRows.Block337.matrixQ
    ReplayFlagActions.Block337.keys

theorem termSlice_full : termSlice 0 265 (by decide) = terms := by
  rw [terms_numeric]
  exact replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ 265) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block337
end
end
