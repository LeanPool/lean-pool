/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block332.PageCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock332.B0045
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock332.B0054
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 640 through 703 of block 332. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block332

open EN.Certificate.ReplayGluingRows.Block332 VerifiedFlagAction

/-- The data at page 20480 of the chunked certificate array. -/
def page20480 : RepresentativePage block root flagsPresent where
  representatives := Representatives20480.representativesPart
  coordinates := points20480
  checked := coordinatesOfList Representatives20480.representativesPart points20480 (by checked_rfl)
/-- The data at page 20512 of the chunked certificate array. -/
def page20512 : RepresentativePage block root flagsPresent where
  representatives := Representatives20512.representativesPart
  coordinates := points20512
  checked := coordinatesOfList Representatives20512.representativesPart points20512 (by checked_rfl)
/-- The data at page 20544 of the chunked certificate array. -/
def page20544 : RepresentativePage block root flagsPresent where
  representatives := Representatives20544.representativesPart
  coordinates := points20544
  checked := coordinatesOfList Representatives20544.representativesPart points20544 (by checked_rfl)
/-- The data at page 20576 of the chunked certificate array. -/
def page20576 : RepresentativePage block root flagsPresent where
  representatives := Representatives20576.representativesPart
  coordinates := points20576
  checked := coordinatesOfList Representatives20576.representativesPart points20576 (by checked_rfl)
/-- The data at page 20608 of the chunked certificate array. -/
def page20608 : RepresentativePage block root flagsPresent where
  representatives := Representatives20608.representativesPart
  coordinates := points20608
  checked := coordinatesOfList Representatives20608.representativesPart points20608 (by checked_rfl)
/-- The data at page 20640 of the chunked certificate array. -/
def page20640 : RepresentativePage block root flagsPresent where
  representatives := Representatives20640.representativesPart
  coordinates := points20640
  checked := coordinatesOfList Representatives20640.representativesPart points20640 (by checked_rfl)
/-- The data at page 20672 of the chunked certificate array. -/
def page20672 : RepresentativePage block root flagsPresent where
  representatives := Representatives20672.representativesPart
  coordinates := points20672
  checked := coordinatesOfList Representatives20672.representativesPart points20672 (by checked_rfl)
/-- The data at page 20704 of the chunked certificate array. -/
def page20704 : RepresentativePage block root flagsPresent where
  representatives := Representatives20704.representativesPart
  coordinates := points20704
  checked := coordinatesOfList Representatives20704.representativesPart points20704 (by checked_rfl)
/-- The data at page 20736 of the chunked certificate array. -/
def page20736 : RepresentativePage block root flagsPresent where
  representatives := Representatives20736.representativesPart
  coordinates := points20736
  checked := coordinatesOfList Representatives20736.representativesPart points20736 (by checked_rfl)
/-- The data at page 20768 of the chunked certificate array. -/
def page20768 : RepresentativePage block root flagsPresent where
  representatives := Representatives20768.representativesPart
  coordinates := points20768
  checked := coordinatesOfList Representatives20768.representativesPart points20768 (by checked_rfl)
/-- The data at page 20800 of the chunked certificate array. -/
def page20800 : RepresentativePage block root flagsPresent where
  representatives := Representatives20800.representativesPart
  coordinates := points20800
  checked := coordinatesOfList Representatives20800.representativesPart points20800 (by checked_rfl)
/-- The data at page 20832 of the chunked certificate array. -/
def page20832 : RepresentativePage block root flagsPresent where
  representatives := Representatives20832.representativesPart
  coordinates := points20832
  checked := coordinatesOfList Representatives20832.representativesPart points20832 (by checked_rfl)
/-- The data at page 20864 of the chunked certificate array. -/
def page20864 : RepresentativePage block root flagsPresent where
  representatives := Representatives20864.representativesPart
  coordinates := points20864
  checked := coordinatesOfList Representatives20864.representativesPart points20864 (by checked_rfl)
/-- The data at page 20896 of the chunked certificate array. -/
def page20896 : RepresentativePage block root flagsPresent where
  representatives := Representatives20896.representativesPart
  coordinates := points20896
  checked := coordinatesOfList Representatives20896.representativesPart points20896 (by checked_rfl)
/-- The data at page 20928 of the chunked certificate array. -/
def page20928 : RepresentativePage block root flagsPresent where
  representatives := Representatives20928.representativesPart
  coordinates := points20928
  checked := coordinatesOfList Representatives20928.representativesPart points20928 (by checked_rfl)
/-- The data at page 20960 of the chunked certificate array. -/
def page20960 : RepresentativePage block root flagsPresent where
  representatives := Representatives20960.representativesPart
  coordinates := points20960
  checked := coordinatesOfList Representatives20960.representativesPart points20960 (by checked_rfl)
/-- The data at page 20992 of the chunked certificate array. -/
def page20992 : RepresentativePage block root flagsPresent where
  representatives := Representatives20992.representativesPart
  coordinates := points20992
  checked := coordinatesOfList Representatives20992.representativesPart points20992 (by checked_rfl)
/-- The data at page 21024 of the chunked certificate array. -/
def page21024 : RepresentativePage block root flagsPresent where
  representatives := Representatives21024.representativesPart
  coordinates := points21024
  checked := coordinatesOfList Representatives21024.representativesPart points21024 (by checked_rfl)
/-- The data at page 21056 of the chunked certificate array. -/
def page21056 : RepresentativePage block root flagsPresent where
  representatives := Representatives21056.representativesPart
  coordinates := points21056
  checked := coordinatesOfList Representatives21056.representativesPart points21056 (by checked_rfl)
/-- The data at page 21088 of the chunked certificate array. -/
def page21088 : RepresentativePage block root flagsPresent where
  representatives := Representatives21088.representativesPart
  coordinates := points21088
  checked := coordinatesOfList Representatives21088.representativesPart points21088 (by checked_rfl)
/-- The data at page 21120 of the chunked certificate array. -/
def page21120 : RepresentativePage block root flagsPresent where
  representatives := Representatives21120.representativesPart
  coordinates := points21120
  checked := coordinatesOfList Representatives21120.representativesPart points21120 (by checked_rfl)
/-- The data at page 21152 of the chunked certificate array. -/
def page21152 : RepresentativePage block root flagsPresent where
  representatives := Representatives21152.representativesPart
  coordinates := points21152
  checked := coordinatesOfList Representatives21152.representativesPart points21152 (by checked_rfl)
/-- The data at page 21184 of the chunked certificate array. -/
def page21184 : RepresentativePage block root flagsPresent where
  representatives := Representatives21184.representativesPart
  coordinates := points21184
  checked := coordinatesOfList Representatives21184.representativesPart points21184 (by checked_rfl)
/-- The data at page 21216 of the chunked certificate array. -/
def page21216 : RepresentativePage block root flagsPresent where
  representatives := Representatives21216.representativesPart
  coordinates := points21216
  checked := coordinatesOfList Representatives21216.representativesPart points21216 (by checked_rfl)
/-- The data at page 21248 of the chunked certificate array. -/
def page21248 : RepresentativePage block root flagsPresent where
  representatives := Representatives21248.representativesPart
  coordinates := points21248
  checked := coordinatesOfList Representatives21248.representativesPart points21248 (by checked_rfl)
/-- The data at page 21280 of the chunked certificate array. -/
def page21280 : RepresentativePage block root flagsPresent where
  representatives := Representatives21280.representativesPart
  coordinates := points21280
  checked := coordinatesOfList Representatives21280.representativesPart points21280 (by checked_rfl)
/-- The data at page 21312 of the chunked certificate array. -/
def page21312 : RepresentativePage block root flagsPresent where
  representatives := Representatives21312.representativesPart
  coordinates := points21312
  checked := coordinatesOfList Representatives21312.representativesPart points21312 (by checked_rfl)
/-- The data at page 21344 of the chunked certificate array. -/
def page21344 : RepresentativePage block root flagsPresent where
  representatives := Representatives21344.representativesPart
  coordinates := points21344
  checked := coordinatesOfList Representatives21344.representativesPart points21344 (by checked_rfl)
/-- The data at page 21376 of the chunked certificate array. -/
def page21376 : RepresentativePage block root flagsPresent where
  representatives := Representatives21376.representativesPart
  coordinates := points21376
  checked := coordinatesOfList Representatives21376.representativesPart points21376 (by checked_rfl)
/-- The data at page 21408 of the chunked certificate array. -/
def page21408 : RepresentativePage block root flagsPresent where
  representatives := Representatives21408.representativesPart
  coordinates := points21408
  checked := coordinatesOfList Representatives21408.representativesPart points21408 (by checked_rfl)
/-- The data at page 21440 of the chunked certificate array. -/
def page21440 : RepresentativePage block root flagsPresent where
  representatives := Representatives21440.representativesPart
  coordinates := points21440
  checked := coordinatesOfList Representatives21440.representativesPart points21440 (by checked_rfl)
/-- The data at page 21472 of the chunked certificate array. -/
def page21472 : RepresentativePage block root flagsPresent where
  representatives := Representatives21472.representativesPart
  coordinates := points21472
  checked := coordinatesOfList Representatives21472.representativesPart points21472 (by checked_rfl)
/-- The data at page 21504 of the chunked certificate array. -/
def page21504 : RepresentativePage block root flagsPresent where
  representatives := Representatives21504.representativesPart
  coordinates := points21504
  checked := coordinatesOfList Representatives21504.representativesPart points21504 (by checked_rfl)
/-- The data at page 21536 of the chunked certificate array. -/
def page21536 : RepresentativePage block root flagsPresent where
  representatives := Representatives21536.representativesPart
  coordinates := points21536
  checked := coordinatesOfList Representatives21536.representativesPart points21536 (by checked_rfl)
/-- The data at page 21568 of the chunked certificate array. -/
def page21568 : RepresentativePage block root flagsPresent where
  representatives := Representatives21568.representativesPart
  coordinates := points21568
  checked := coordinatesOfList Representatives21568.representativesPart points21568 (by checked_rfl)
/-- The data at page 21600 of the chunked certificate array. -/
def page21600 : RepresentativePage block root flagsPresent where
  representatives := Representatives21600.representativesPart
  coordinates := points21600
  checked := coordinatesOfList Representatives21600.representativesPart points21600 (by checked_rfl)
/-- The data at page 21632 of the chunked certificate array. -/
def page21632 : RepresentativePage block root flagsPresent where
  representatives := Representatives21632.representativesPart
  coordinates := points21632
  checked := coordinatesOfList Representatives21632.representativesPart points21632 (by checked_rfl)
/-- The data at page 21664 of the chunked certificate array. -/
def page21664 : RepresentativePage block root flagsPresent where
  representatives := Representatives21664.representativesPart
  coordinates := points21664
  checked := coordinatesOfList Representatives21664.representativesPart points21664 (by checked_rfl)
/-- The data at page 21696 of the chunked certificate array. -/
def page21696 : RepresentativePage block root flagsPresent where
  representatives := Representatives21696.representativesPart
  coordinates := points21696
  checked := coordinatesOfList Representatives21696.representativesPart points21696 (by checked_rfl)
/-- The data at page 21728 of the chunked certificate array. -/
def page21728 : RepresentativePage block root flagsPresent where
  representatives := Representatives21728.representativesPart
  coordinates := points21728
  checked := coordinatesOfList Representatives21728.representativesPart points21728 (by checked_rfl)
/-- The data at page 21760 of the chunked certificate array. -/
def page21760 : RepresentativePage block root flagsPresent where
  representatives := Representatives21760.representativesPart
  coordinates := points21760
  checked := coordinatesOfList Representatives21760.representativesPart points21760 (by checked_rfl)
/-- The data at page 21792 of the chunked certificate array. -/
def page21792 : RepresentativePage block root flagsPresent where
  representatives := Representatives21792.representativesPart
  coordinates := points21792
  checked := coordinatesOfList Representatives21792.representativesPart points21792 (by checked_rfl)
/-- The data at page 21824 of the chunked certificate array. -/
def page21824 : RepresentativePage block root flagsPresent where
  representatives := Representatives21824.representativesPart
  coordinates := points21824
  checked := coordinatesOfList Representatives21824.representativesPart points21824 (by checked_rfl)
/-- The data at page 21856 of the chunked certificate array. -/
def page21856 : RepresentativePage block root flagsPresent where
  representatives := Representatives21856.representativesPart
  coordinates := points21856
  checked := coordinatesOfList Representatives21856.representativesPart points21856 (by checked_rfl)
/-- The data at page 21888 of the chunked certificate array. -/
def page21888 : RepresentativePage block root flagsPresent where
  representatives := Representatives21888.representativesPart
  coordinates := points21888
  checked := coordinatesOfList Representatives21888.representativesPart points21888 (by checked_rfl)
/-- The data at page 21920 of the chunked certificate array. -/
def page21920 : RepresentativePage block root flagsPresent where
  representatives := Representatives21920.representativesPart
  coordinates := points21920
  checked := coordinatesOfList Representatives21920.representativesPart points21920 (by checked_rfl)
/-- The data at page 21952 of the chunked certificate array. -/
def page21952 : RepresentativePage block root flagsPresent where
  representatives := Representatives21952.representativesPart
  coordinates := points21952
  checked := coordinatesOfList Representatives21952.representativesPart points21952 (by checked_rfl)
/-- The data at page 21984 of the chunked certificate array. -/
def page21984 : RepresentativePage block root flagsPresent where
  representatives := Representatives21984.representativesPart
  coordinates := points21984
  checked := coordinatesOfList Representatives21984.representativesPart points21984 (by checked_rfl)
/-- The data at page 22016 of the chunked certificate array. -/
def page22016 : RepresentativePage block root flagsPresent where
  representatives := Representatives22016.representativesPart
  coordinates := points22016
  checked := coordinatesOfList Representatives22016.representativesPart points22016 (by checked_rfl)
/-- The data at page 22048 of the chunked certificate array. -/
def page22048 : RepresentativePage block root flagsPresent where
  representatives := Representatives22048.representativesPart
  coordinates := points22048
  checked := coordinatesOfList Representatives22048.representativesPart points22048 (by checked_rfl)
/-- The data at page 22080 of the chunked certificate array. -/
def page22080 : RepresentativePage block root flagsPresent where
  representatives := Representatives22080.representativesPart
  coordinates := points22080
  checked := coordinatesOfList Representatives22080.representativesPart points22080 (by checked_rfl)
/-- The data at page 22112 of the chunked certificate array. -/
def page22112 : RepresentativePage block root flagsPresent where
  representatives := Representatives22112.representativesPart
  coordinates := points22112
  checked := coordinatesOfList Representatives22112.representativesPart points22112 (by checked_rfl)
/-- The data at page 22144 of the chunked certificate array. -/
def page22144 : RepresentativePage block root flagsPresent where
  representatives := Representatives22144.representativesPart
  coordinates := points22144
  checked := coordinatesOfList Representatives22144.representativesPart points22144 (by checked_rfl)
/-- The data at page 22176 of the chunked certificate array. -/
def page22176 : RepresentativePage block root flagsPresent where
  representatives := Representatives22176.representativesPart
  coordinates := points22176
  checked := coordinatesOfList Representatives22176.representativesPart points22176 (by checked_rfl)
/-- The data at page 22208 of the chunked certificate array. -/
def page22208 : RepresentativePage block root flagsPresent where
  representatives := Representatives22208.representativesPart
  coordinates := points22208
  checked := coordinatesOfList Representatives22208.representativesPart points22208 (by checked_rfl)
/-- The data at page 22240 of the chunked certificate array. -/
def page22240 : RepresentativePage block root flagsPresent where
  representatives := Representatives22240.representativesPart
  coordinates := points22240
  checked := coordinatesOfList Representatives22240.representativesPart points22240 (by checked_rfl)
/-- The data at page 22272 of the chunked certificate array. -/
def page22272 : RepresentativePage block root flagsPresent where
  representatives := Representatives22272.representativesPart
  coordinates := points22272
  checked := coordinatesOfList Representatives22272.representativesPart points22272 (by checked_rfl)
/-- The data at page 22304 of the chunked certificate array. -/
def page22304 : RepresentativePage block root flagsPresent where
  representatives := Representatives22304.representativesPart
  coordinates := points22304
  checked := coordinatesOfList Representatives22304.representativesPart points22304 (by checked_rfl)
/-- The data at page 22336 of the chunked certificate array. -/
def page22336 : RepresentativePage block root flagsPresent where
  representatives := Representatives22336.representativesPart
  coordinates := points22336
  checked := coordinatesOfList Representatives22336.representativesPart points22336 (by checked_rfl)
/-- The data at page 22368 of the chunked certificate array. -/
def page22368 : RepresentativePage block root flagsPresent where
  representatives := Representatives22368.representativesPart
  coordinates := points22368
  checked := coordinatesOfList Representatives22368.representativesPart points22368 (by checked_rfl)
/-- The data at page 22400 of the chunked certificate array. -/
def page22400 : RepresentativePage block root flagsPresent where
  representatives := Representatives22400.representativesPart
  coordinates := points22400
  checked := coordinatesOfList Representatives22400.representativesPart points22400 (by checked_rfl)
/-- The data at page 22432 of the chunked certificate array. -/
def page22432 : RepresentativePage block root flagsPresent where
  representatives := Representatives22432.representativesPart
  coordinates := points22432
  checked := coordinatesOfList Representatives22432.representativesPart points22432 (by checked_rfl)
/-- The data at page 22464 of the chunked certificate array. -/
def page22464 : RepresentativePage block root flagsPresent where
  representatives := Representatives22464.representativesPart
  coordinates := points22464
  checked := coordinatesOfList Representatives22464.representativesPart points22464 (by checked_rfl)
/-- The data at page 22496 of the chunked certificate array. -/
def page22496 : RepresentativePage block root flagsPresent where
  representatives := Representatives22496.representativesPart
  coordinates := points22496
  checked := coordinatesOfList Representatives22496.representativesPart points22496 (by checked_rfl)

/-- The checked representative pages from 20480 to 22496, in row order. -/
def pagesFrom20480 : Array (RepresentativePage block root flagsPresent) :=
  #[page20480, page20512, page20544, page20576, page20608, page20640, page20672, page20704,
    page20736, page20768, page20800, page20832, page20864, page20896, page20928, page20960,
    page20992, page21024, page21056, page21088, page21120, page21152, page21184, page21216,
    page21248, page21280, page21312, page21344, page21376, page21408, page21440, page21472,
    page21504, page21536, page21568, page21600, page21632, page21664, page21696, page21728,
    page21760, page21792, page21824, page21856, page21888, page21920, page21952, page21984,
    page22016, page22048, page22080, page22112, page22144, page22176, page22208, page22240,
    page22272, page22304, page22336, page22368, page22400, page22432, page22464, page22496]

/-- The numerical coordinates from pages 20480 to 22496, in the same order. -/
def numericFrom20480 : Array (Array (ℕ × ℕ)) :=
  #[points20480, points20512, points20544, points20576, points20608, points20640, points20672,
    points20704, points20736, points20768, points20800, points20832, points20864, points20896,
    points20928, points20960, points20992, points21024, points21056, points21088, points21120,
    points21152, points21184, points21216, points21248, points21280, points21312, points21344,
    points21376, points21408, points21440, points21472, points21504, points21536, points21568,
    points21600, points21632, points21664, points21696, points21728, points21760, points21792,
    points21824, points21856, points21888, points21920, points21952, points21984, points22016,
    points22048, points22080, points22112, points22144, points22176, points22208, points22240,
    points22272, points22304, points22336, points22368, points22400, points22432, points22464,
    points22496]

theorem coordinatesFrom20480 :
    pagesFrom20480.map (fun page => page.coordinates) = numericFrom20480 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block332

end
