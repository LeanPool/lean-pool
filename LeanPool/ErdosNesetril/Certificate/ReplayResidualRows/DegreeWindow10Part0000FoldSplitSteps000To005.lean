/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000FoldSplitSteps030To037
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject000To005

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000FoldSplitSteps022To029 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.FoldSplit


theorem foldAt029 :
    prefix029 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 29)
      (leftInput.drop 13766) (rightInput.drop 14848) = rows := by
  change prefix029 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 30) (leftInput.drop 13766) (rightInput.drop 14848) = rows
  exact attachCheckedSlice leftInput rightInput prefix029
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice029.rows rows
    13766 14848 512 512 14278 15360 (schedule.drop 30) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice029.checked)
    foldAt030

theorem foldAt028 :
    prefix028 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 28)
      (leftInput.drop 13254) (rightInput.drop 14336) = rows := by
  change prefix028 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 29) (leftInput.drop 13254) (rightInput.drop 14336) = rows
  exact attachCheckedSlice leftInput rightInput prefix028
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice028.rows rows
    13254 14336 512 512 13766 14848 (schedule.drop 29) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice028.checked)
    foldAt029

theorem foldAt027 :
    prefix027 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 27)
      (leftInput.drop 12742) (rightInput.drop 13824) = rows := by
  change prefix027 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 28) (leftInput.drop 12742) (rightInput.drop 13824) = rows
  exact attachCheckedSlice leftInput rightInput prefix027
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice027.rows rows
    12742 13824 512 512 13254 14336 (schedule.drop 28) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice027.checked)
    foldAt028

theorem foldAt026 :
    prefix026 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 26)
      (leftInput.drop 12230) (rightInput.drop 13312) = rows := by
  change prefix026 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 27) (leftInput.drop 12230) (rightInput.drop 13312) = rows
  exact attachCheckedSlice leftInput rightInput prefix026
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice026.rows rows
    12230 13312 512 512 12742 13824 (schedule.drop 27) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice026.checked)
    foldAt027

theorem foldAt025 :
    prefix025 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 25)
      (leftInput.drop 11718) (rightInput.drop 12800) = rows := by
  change prefix025 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 26) (leftInput.drop 11718) (rightInput.drop 12800) = rows
  exact attachCheckedSlice leftInput rightInput prefix025
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice025.rows rows
    11718 12800 512 512 12230 13312 (schedule.drop 26) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice025.checked)
    foldAt026

theorem foldAt024 :
    prefix024 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 24)
      (leftInput.drop 11206) (rightInput.drop 12288) = rows := by
  change prefix024 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 25) (leftInput.drop 11206) (rightInput.drop 12288) = rows
  exact attachCheckedSlice leftInput rightInput prefix024
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice024.rows rows
    11206 12288 512 512 11718 12800 (schedule.drop 25) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice024.checked)
    foldAt025

theorem foldAt023 :
    prefix023 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 23)
      (leftInput.drop 10694) (rightInput.drop 11776) = rows := by
  change prefix023 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 24) (leftInput.drop 10694) (rightInput.drop 11776) = rows
  exact attachCheckedSlice leftInput rightInput prefix023
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice023.rows rows
    10694 11776 512 512 11206 12288 (schedule.drop 24) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice023.checked)
    foldAt024

theorem foldAt022 :
    prefix022 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 22)
      (leftInput.drop 10182) (rightInput.drop 11264) = rows := by
  change prefix022 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 23) (leftInput.drop 10182) (rightInput.drop 11264) = rows
  exact attachCheckedSlice leftInput rightInput prefix022
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice022.rows rows
    10182 11264 512 512 10694 11776 (schedule.drop 23) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice022.checked)
    foldAt023

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000FoldSplitSteps014To021 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.FoldSplit


theorem foldAt021 :
    prefix021 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 21)
      (leftInput.drop 9670) (rightInput.drop 10752) = rows := by
  change prefix021 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 22) (leftInput.drop 9670) (rightInput.drop 10752) = rows
  exact attachCheckedSlice leftInput rightInput prefix021
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice021.rows rows
    9670 10752 512 512 10182 11264 (schedule.drop 22) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice021.checked)
    foldAt022

theorem foldAt020 :
    prefix020 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 20)
      (leftInput.drop 9158) (rightInput.drop 10240) = rows := by
  change prefix020 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 21) (leftInput.drop 9158) (rightInput.drop 10240) = rows
  exact attachCheckedSlice leftInput rightInput prefix020
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice020.rows rows
    9158 10240 512 512 9670 10752 (schedule.drop 21) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice020.checked)
    foldAt021

theorem foldAt019 :
    prefix019 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 19)
      (leftInput.drop 8646) (rightInput.drop 9728) = rows := by
  change prefix019 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 20) (leftInput.drop 8646) (rightInput.drop 9728) = rows
  exact attachCheckedSlice leftInput rightInput prefix019
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice019.rows rows
    8646 9728 512 512 9158 10240 (schedule.drop 20) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice019.checked)
    foldAt020

theorem foldAt018 :
    prefix018 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 18)
      (leftInput.drop 8134) (rightInput.drop 9216) = rows := by
  change prefix018 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 19) (leftInput.drop 8134) (rightInput.drop 9216) = rows
  exact attachCheckedSlice leftInput rightInput prefix018
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice018.rows rows
    8134 9216 512 512 8646 9728 (schedule.drop 19) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice018.checked)
    foldAt019

theorem foldAt017 :
    prefix017 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 17)
      (leftInput.drop 7622) (rightInput.drop 8704) = rows := by
  change prefix017 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 18) (leftInput.drop 7622) (rightInput.drop 8704) = rows
  exact attachCheckedSlice leftInput rightInput prefix017
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice017.rows rows
    7622 8704 512 512 8134 9216 (schedule.drop 18) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice017.checked)
    foldAt018

theorem foldAt016 :
    prefix016 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 16)
      (leftInput.drop 7110) (rightInput.drop 8192) = rows := by
  change prefix016 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 17) (leftInput.drop 7110) (rightInput.drop 8192) = rows
  exact attachCheckedSlice leftInput rightInput prefix016
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice016.rows rows
    7110 8192 512 512 7622 8704 (schedule.drop 17) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice016.checked)
    foldAt017

theorem foldAt015 :
    prefix015 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 15)
      (leftInput.drop 6598) (rightInput.drop 7680) = rows := by
  change prefix015 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 16) (leftInput.drop 6598) (rightInput.drop 7680) = rows
  exact attachCheckedSlice leftInput rightInput prefix015
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice015.rows rows
    6598 7680 512 512 7110 8192 (schedule.drop 16) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice015.checked)
    foldAt016

theorem foldAt014 :
    prefix014 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 14)
      (leftInput.drop 6086) (rightInput.drop 7168) = rows := by
  change prefix014 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 15) (leftInput.drop 6086) (rightInput.drop 7168) = rows
  exact attachCheckedSlice leftInput rightInput prefix014
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice014.rows rows
    6086 7168 512 512 6598 7680 (schedule.drop 15) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice014.checked)
    foldAt015

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000FoldSplitSteps006To013 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.FoldSplit


theorem foldAt013 :
    prefix013 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 13)
      (leftInput.drop 5578) (rightInput.drop 6656) = rows := by
  change prefix013 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((508, 512) :: schedule.drop 14) (leftInput.drop 5578) (rightInput.drop 6656) = rows
  exact attachCheckedSlice leftInput rightInput prefix013
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice013.rows rows
    5578 6656 508 512 6086 7168 (schedule.drop 14) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice013.checked)
    foldAt014

theorem foldAt012 :
    prefix012 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 12)
      (leftInput.drop 5068) (rightInput.drop 6144) = rows := by
  change prefix012 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((510, 512) :: schedule.drop 13) (leftInput.drop 5068) (rightInput.drop 6144) = rows
  exact attachCheckedSlice leftInput rightInput prefix012
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice012.rows rows
    5068 6144 510 512 5578 6656 (schedule.drop 13) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice012.checked)
    foldAt013

theorem foldAt011 :
    prefix011 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 11)
      (leftInput.drop 4561) (rightInput.drop 5632) = rows := by
  change prefix011 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((507, 512) :: schedule.drop 12) (leftInput.drop 4561) (rightInput.drop 5632) = rows
  exact attachCheckedSlice leftInput rightInput prefix011
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice011.rows rows
    4561 5632 507 512 5068 6144 (schedule.drop 12) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice011.checked)
    foldAt012

theorem foldAt010 :
    prefix010 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 10)
      (leftInput.drop 4056) (rightInput.drop 5120) = rows := by
  change prefix010 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((505, 512) :: schedule.drop 11) (leftInput.drop 4056) (rightInput.drop 5120) = rows
  exact attachCheckedSlice leftInput rightInput prefix010
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice010.rows rows
    4056 5120 505 512 4561 5632 (schedule.drop 11) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice010.checked)
    foldAt011

theorem foldAt009 :
    prefix009 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 9)
      (leftInput.drop 3551) (rightInput.drop 4608) = rows := by
  change prefix009 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((505, 512) :: schedule.drop 10) (leftInput.drop 3551) (rightInput.drop 4608) = rows
  exact attachCheckedSlice leftInput rightInput prefix009
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice009.rows rows
    3551 4608 505 512 4056 5120 (schedule.drop 10) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice009.checked)
    foldAt010

theorem foldAt008 :
    prefix008 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 8)
      (leftInput.drop 3049) (rightInput.drop 4096) = rows := by
  change prefix008 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((502, 512) :: schedule.drop 9) (leftInput.drop 3049) (rightInput.drop 4096) = rows
  exact attachCheckedSlice leftInput rightInput prefix008
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice008.rows rows
    3049 4096 502 512 3551 4608 (schedule.drop 9) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice008.checked)
    foldAt009

theorem foldAt007 :
    prefix007 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 7)
      (leftInput.drop 2537) (rightInput.drop 3584) = rows := by
  change prefix007 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 8) (leftInput.drop 2537) (rightInput.drop 3584) = rows
  exact attachCheckedSlice leftInput rightInput prefix007
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice007.rows rows
    2537 3584 512 512 3049 4096 (schedule.drop 8) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice007.checked)
    foldAt008

theorem foldAt006 :
    prefix006 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 6)
      (leftInput.drop 2041) (rightInput.drop 3072) = rows := by
  change prefix006 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((496, 512) :: schedule.drop 7) (leftInput.drop 2041) (rightInput.drop 3072) = rows
  exact attachCheckedSlice leftInput rightInput prefix006
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice006.rows rows
    2041 3072 496 512 2537 3584 (schedule.drop 7) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice006.checked)
    foldAt007

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000FoldSplitSteps000To005 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.FoldSplit


theorem foldAt005 :
    prefix005 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 5)
      (leftInput.drop 1544) (rightInput.drop 2560) = rows := by
  change prefix005 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((497, 512) :: schedule.drop 6) (leftInput.drop 1544) (rightInput.drop 2560) = rows
  exact attachCheckedSlice leftInput rightInput prefix005
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice005.rows rows
    1544 2560 497 512 2041 3072 (schedule.drop 6) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice005.checked)
    foldAt006

theorem foldAt004 :
    prefix004 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 4)
      (leftInput.drop 1038) (rightInput.drop 2048) = rows := by
  change prefix004 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((506, 512) :: schedule.drop 5) (leftInput.drop 1038) (rightInput.drop 2048) = rows
  exact attachCheckedSlice leftInput rightInput prefix004
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice004.rows rows
    1038 2048 506 512 1544 2560 (schedule.drop 5) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice004.checked)
    foldAt005

theorem foldAt003 :
    prefix003 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 3)
      (leftInput.drop 591) (rightInput.drop 1536) = rows := by
  change prefix003 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((447, 512) :: schedule.drop 4) (leftInput.drop 591) (rightInput.drop 1536) = rows
  exact attachCheckedSlice leftInput rightInput prefix003
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice003.rows rows
    591 1536 447 512 1038 2048 (schedule.drop 4) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice003.checked)
    foldAt004

theorem foldAt002 :
    prefix002 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 2)
      (leftInput.drop 140) (rightInput.drop 1024) = rows := by
  change prefix002 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((451, 512) :: schedule.drop 3) (leftInput.drop 140) (rightInput.drop 1024) = rows
  exact attachCheckedSlice leftInput rightInput prefix002
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice002.rows rows
    140 1024 451 512 591 1536 (schedule.drop 3) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice002.checked)
    foldAt003

theorem foldAt001 :
    prefix001 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 1)
      (leftInput.drop 0) (rightInput.drop 512) = rows := by
  change prefix001 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((140, 512) :: schedule.drop 2) (leftInput.drop 0) (rightInput.drop 512) = rows
  exact attachCheckedSlice leftInput rightInput prefix001
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice001.rows rows
    0 512 140 512 140 1024 (schedule.drop 2) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice001.checked)
    foldAt002

theorem foldAt000 :
    prefix000 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 0)
      (leftInput.drop 0) (rightInput.drop 0) = rows := by
  change prefix000 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((0, 512) :: schedule.drop 1) (leftInput.drop 0) (rightInput.drop 0) = rows
  exact attachCheckedSlice leftInput rightInput prefix000
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice000.rows rows
    0 0 0 512 0 512 (schedule.drop 1) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice000.checked)
    foldAt001

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.FoldSplit
end
end
