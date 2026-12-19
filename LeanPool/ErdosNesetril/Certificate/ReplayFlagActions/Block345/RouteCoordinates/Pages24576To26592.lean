/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates.NumericPagePartition
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0063
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0072
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 768 through 831 of block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The data at page 24576 of the chunked certificate array. -/
def page24576 : RepresentativePage block root flagsPresent where
  representatives := Representatives24576.representativesPart
  coordinates := points24576
  checked := coordinatesOfList Representatives24576.representativesPart points24576 (by checked_rfl)
/-- The data at page 24608 of the chunked certificate array. -/
def page24608 : RepresentativePage block root flagsPresent where
  representatives := Representatives24608.representativesPart
  coordinates := points24608
  checked := coordinatesOfList Representatives24608.representativesPart points24608 (by checked_rfl)
/-- The data at page 24640 of the chunked certificate array. -/
def page24640 : RepresentativePage block root flagsPresent where
  representatives := Representatives24640.representativesPart
  coordinates := points24640
  checked := coordinatesOfList Representatives24640.representativesPart points24640 (by checked_rfl)
/-- The data at page 24672 of the chunked certificate array. -/
def page24672 : RepresentativePage block root flagsPresent where
  representatives := Representatives24672.representativesPart
  coordinates := points24672
  checked := coordinatesOfList Representatives24672.representativesPart points24672 (by checked_rfl)
/-- The data at page 24704 of the chunked certificate array. -/
def page24704 : RepresentativePage block root flagsPresent where
  representatives := Representatives24704.representativesPart
  coordinates := points24704
  checked := coordinatesOfList Representatives24704.representativesPart points24704 (by checked_rfl)
/-- The data at page 24736 of the chunked certificate array. -/
def page24736 : RepresentativePage block root flagsPresent where
  representatives := Representatives24736.representativesPart
  coordinates := points24736
  checked := coordinatesOfList Representatives24736.representativesPart points24736 (by checked_rfl)
/-- The data at page 24768 of the chunked certificate array. -/
def page24768 : RepresentativePage block root flagsPresent where
  representatives := Representatives24768.representativesPart
  coordinates := points24768
  checked := coordinatesOfList Representatives24768.representativesPart points24768 (by checked_rfl)
/-- The data at page 24800 of the chunked certificate array. -/
def page24800 : RepresentativePage block root flagsPresent where
  representatives := Representatives24800.representativesPart
  coordinates := points24800
  checked := coordinatesOfList Representatives24800.representativesPart points24800 (by checked_rfl)
/-- The data at page 24832 of the chunked certificate array. -/
def page24832 : RepresentativePage block root flagsPresent where
  representatives := Representatives24832.representativesPart
  coordinates := points24832
  checked := coordinatesOfList Representatives24832.representativesPart points24832 (by checked_rfl)
/-- The data at page 24864 of the chunked certificate array. -/
def page24864 : RepresentativePage block root flagsPresent where
  representatives := Representatives24864.representativesPart
  coordinates := points24864
  checked := coordinatesOfList Representatives24864.representativesPart points24864 (by checked_rfl)
/-- The data at page 24896 of the chunked certificate array. -/
def page24896 : RepresentativePage block root flagsPresent where
  representatives := Representatives24896.representativesPart
  coordinates := points24896
  checked := coordinatesOfList Representatives24896.representativesPart points24896 (by checked_rfl)
/-- The data at page 24928 of the chunked certificate array. -/
def page24928 : RepresentativePage block root flagsPresent where
  representatives := Representatives24928.representativesPart
  coordinates := points24928
  checked := coordinatesOfList Representatives24928.representativesPart points24928 (by checked_rfl)
/-- The data at page 24960 of the chunked certificate array. -/
def page24960 : RepresentativePage block root flagsPresent where
  representatives := Representatives24960.representativesPart
  coordinates := points24960
  checked := coordinatesOfList Representatives24960.representativesPart points24960 (by checked_rfl)
/-- The data at page 24992 of the chunked certificate array. -/
def page24992 : RepresentativePage block root flagsPresent where
  representatives := Representatives24992.representativesPart
  coordinates := points24992
  checked := coordinatesOfList Representatives24992.representativesPart points24992 (by checked_rfl)
/-- The data at page 25024 of the chunked certificate array. -/
def page25024 : RepresentativePage block root flagsPresent where
  representatives := Representatives25024.representativesPart
  coordinates := points25024
  checked := coordinatesOfList Representatives25024.representativesPart points25024 (by checked_rfl)
/-- The data at page 25056 of the chunked certificate array. -/
def page25056 : RepresentativePage block root flagsPresent where
  representatives := Representatives25056.representativesPart
  coordinates := points25056
  checked := coordinatesOfList Representatives25056.representativesPart points25056 (by checked_rfl)
/-- The data at page 25088 of the chunked certificate array. -/
def page25088 : RepresentativePage block root flagsPresent where
  representatives := Representatives25088.representativesPart
  coordinates := points25088
  checked := coordinatesOfList Representatives25088.representativesPart points25088 (by checked_rfl)
/-- The data at page 25120 of the chunked certificate array. -/
def page25120 : RepresentativePage block root flagsPresent where
  representatives := Representatives25120.representativesPart
  coordinates := points25120
  checked := coordinatesOfList Representatives25120.representativesPart points25120 (by checked_rfl)
/-- The data at page 25152 of the chunked certificate array. -/
def page25152 : RepresentativePage block root flagsPresent where
  representatives := Representatives25152.representativesPart
  coordinates := points25152
  checked := coordinatesOfList Representatives25152.representativesPart points25152 (by checked_rfl)
/-- The data at page 25184 of the chunked certificate array. -/
def page25184 : RepresentativePage block root flagsPresent where
  representatives := Representatives25184.representativesPart
  coordinates := points25184
  checked := coordinatesOfList Representatives25184.representativesPart points25184 (by checked_rfl)
/-- The data at page 25216 of the chunked certificate array. -/
def page25216 : RepresentativePage block root flagsPresent where
  representatives := Representatives25216.representativesPart
  coordinates := points25216
  checked := coordinatesOfList Representatives25216.representativesPart points25216 (by checked_rfl)
/-- The data at page 25248 of the chunked certificate array. -/
def page25248 : RepresentativePage block root flagsPresent where
  representatives := Representatives25248.representativesPart
  coordinates := points25248
  checked := coordinatesOfList Representatives25248.representativesPart points25248 (by checked_rfl)
/-- The data at page 25280 of the chunked certificate array. -/
def page25280 : RepresentativePage block root flagsPresent where
  representatives := Representatives25280.representativesPart
  coordinates := points25280
  checked := coordinatesOfList Representatives25280.representativesPart points25280 (by checked_rfl)
/-- The data at page 25312 of the chunked certificate array. -/
def page25312 : RepresentativePage block root flagsPresent where
  representatives := Representatives25312.representativesPart
  coordinates := points25312
  checked := coordinatesOfList Representatives25312.representativesPart points25312 (by checked_rfl)
/-- The data at page 25344 of the chunked certificate array. -/
def page25344 : RepresentativePage block root flagsPresent where
  representatives := Representatives25344.representativesPart
  coordinates := points25344
  checked := coordinatesOfList Representatives25344.representativesPart points25344 (by checked_rfl)
/-- The data at page 25376 of the chunked certificate array. -/
def page25376 : RepresentativePage block root flagsPresent where
  representatives := Representatives25376.representativesPart
  coordinates := points25376
  checked := coordinatesOfList Representatives25376.representativesPart points25376 (by checked_rfl)
/-- The data at page 25408 of the chunked certificate array. -/
def page25408 : RepresentativePage block root flagsPresent where
  representatives := Representatives25408.representativesPart
  coordinates := points25408
  checked := coordinatesOfList Representatives25408.representativesPart points25408 (by checked_rfl)
/-- The data at page 25440 of the chunked certificate array. -/
def page25440 : RepresentativePage block root flagsPresent where
  representatives := Representatives25440.representativesPart
  coordinates := points25440
  checked := coordinatesOfList Representatives25440.representativesPart points25440 (by checked_rfl)
/-- The data at page 25472 of the chunked certificate array. -/
def page25472 : RepresentativePage block root flagsPresent where
  representatives := Representatives25472.representativesPart
  coordinates := points25472
  checked := coordinatesOfList Representatives25472.representativesPart points25472 (by checked_rfl)
/-- The data at page 25504 of the chunked certificate array. -/
def page25504 : RepresentativePage block root flagsPresent where
  representatives := Representatives25504.representativesPart
  coordinates := points25504
  checked := coordinatesOfList Representatives25504.representativesPart points25504 (by checked_rfl)
/-- The data at page 25536 of the chunked certificate array. -/
def page25536 : RepresentativePage block root flagsPresent where
  representatives := Representatives25536.representativesPart
  coordinates := points25536
  checked := coordinatesOfList Representatives25536.representativesPart points25536 (by checked_rfl)
/-- The data at page 25568 of the chunked certificate array. -/
def page25568 : RepresentativePage block root flagsPresent where
  representatives := Representatives25568.representativesPart
  coordinates := points25568
  checked := coordinatesOfList Representatives25568.representativesPart points25568 (by checked_rfl)
/-- The data at page 25600 of the chunked certificate array. -/
def page25600 : RepresentativePage block root flagsPresent where
  representatives := Representatives25600.representativesPart
  coordinates := points25600
  checked := coordinatesOfList Representatives25600.representativesPart points25600 (by checked_rfl)
/-- The data at page 25632 of the chunked certificate array. -/
def page25632 : RepresentativePage block root flagsPresent where
  representatives := Representatives25632.representativesPart
  coordinates := points25632
  checked := coordinatesOfList Representatives25632.representativesPart points25632 (by checked_rfl)
/-- The data at page 25664 of the chunked certificate array. -/
def page25664 : RepresentativePage block root flagsPresent where
  representatives := Representatives25664.representativesPart
  coordinates := points25664
  checked := coordinatesOfList Representatives25664.representativesPart points25664 (by checked_rfl)
/-- The data at page 25696 of the chunked certificate array. -/
def page25696 : RepresentativePage block root flagsPresent where
  representatives := Representatives25696.representativesPart
  coordinates := points25696
  checked := coordinatesOfList Representatives25696.representativesPart points25696 (by checked_rfl)
/-- The data at page 25728 of the chunked certificate array. -/
def page25728 : RepresentativePage block root flagsPresent where
  representatives := Representatives25728.representativesPart
  coordinates := points25728
  checked := coordinatesOfList Representatives25728.representativesPart points25728 (by checked_rfl)
/-- The data at page 25760 of the chunked certificate array. -/
def page25760 : RepresentativePage block root flagsPresent where
  representatives := Representatives25760.representativesPart
  coordinates := points25760
  checked := coordinatesOfList Representatives25760.representativesPart points25760 (by checked_rfl)
/-- The data at page 25792 of the chunked certificate array. -/
def page25792 : RepresentativePage block root flagsPresent where
  representatives := Representatives25792.representativesPart
  coordinates := points25792
  checked := coordinatesOfList Representatives25792.representativesPart points25792 (by checked_rfl)
/-- The data at page 25824 of the chunked certificate array. -/
def page25824 : RepresentativePage block root flagsPresent where
  representatives := Representatives25824.representativesPart
  coordinates := points25824
  checked := coordinatesOfList Representatives25824.representativesPart points25824 (by checked_rfl)
/-- The data at page 25856 of the chunked certificate array. -/
def page25856 : RepresentativePage block root flagsPresent where
  representatives := Representatives25856.representativesPart
  coordinates := points25856
  checked := coordinatesOfList Representatives25856.representativesPart points25856 (by checked_rfl)
/-- The data at page 25888 of the chunked certificate array. -/
def page25888 : RepresentativePage block root flagsPresent where
  representatives := Representatives25888.representativesPart
  coordinates := points25888
  checked := coordinatesOfList Representatives25888.representativesPart points25888 (by checked_rfl)
/-- The data at page 25920 of the chunked certificate array. -/
def page25920 : RepresentativePage block root flagsPresent where
  representatives := Representatives25920.representativesPart
  coordinates := points25920
  checked := coordinatesOfList Representatives25920.representativesPart points25920 (by checked_rfl)
/-- The data at page 25952 of the chunked certificate array. -/
def page25952 : RepresentativePage block root flagsPresent where
  representatives := Representatives25952.representativesPart
  coordinates := points25952
  checked := coordinatesOfList Representatives25952.representativesPart points25952 (by checked_rfl)
/-- The data at page 25984 of the chunked certificate array. -/
def page25984 : RepresentativePage block root flagsPresent where
  representatives := Representatives25984.representativesPart
  coordinates := points25984
  checked := coordinatesOfList Representatives25984.representativesPart points25984 (by checked_rfl)
/-- The data at page 26016 of the chunked certificate array. -/
def page26016 : RepresentativePage block root flagsPresent where
  representatives := Representatives26016.representativesPart
  coordinates := points26016
  checked := coordinatesOfList Representatives26016.representativesPart points26016 (by checked_rfl)
/-- The data at page 26048 of the chunked certificate array. -/
def page26048 : RepresentativePage block root flagsPresent where
  representatives := Representatives26048.representativesPart
  coordinates := points26048
  checked := coordinatesOfList Representatives26048.representativesPart points26048 (by checked_rfl)
/-- The data at page 26080 of the chunked certificate array. -/
def page26080 : RepresentativePage block root flagsPresent where
  representatives := Representatives26080.representativesPart
  coordinates := points26080
  checked := coordinatesOfList Representatives26080.representativesPart points26080 (by checked_rfl)
/-- The data at page 26112 of the chunked certificate array. -/
def page26112 : RepresentativePage block root flagsPresent where
  representatives := Representatives26112.representativesPart
  coordinates := points26112
  checked := coordinatesOfList Representatives26112.representativesPart points26112 (by checked_rfl)
/-- The data at page 26144 of the chunked certificate array. -/
def page26144 : RepresentativePage block root flagsPresent where
  representatives := Representatives26144.representativesPart
  coordinates := points26144
  checked := coordinatesOfList Representatives26144.representativesPart points26144 (by checked_rfl)
/-- The data at page 26176 of the chunked certificate array. -/
def page26176 : RepresentativePage block root flagsPresent where
  representatives := Representatives26176.representativesPart
  coordinates := points26176
  checked := coordinatesOfList Representatives26176.representativesPart points26176 (by checked_rfl)
/-- The data at page 26208 of the chunked certificate array. -/
def page26208 : RepresentativePage block root flagsPresent where
  representatives := Representatives26208.representativesPart
  coordinates := points26208
  checked := coordinatesOfList Representatives26208.representativesPart points26208 (by checked_rfl)
/-- The data at page 26240 of the chunked certificate array. -/
def page26240 : RepresentativePage block root flagsPresent where
  representatives := Representatives26240.representativesPart
  coordinates := points26240
  checked := coordinatesOfList Representatives26240.representativesPart points26240 (by checked_rfl)
/-- The data at page 26272 of the chunked certificate array. -/
def page26272 : RepresentativePage block root flagsPresent where
  representatives := Representatives26272.representativesPart
  coordinates := points26272
  checked := coordinatesOfList Representatives26272.representativesPart points26272 (by checked_rfl)
/-- The data at page 26304 of the chunked certificate array. -/
def page26304 : RepresentativePage block root flagsPresent where
  representatives := Representatives26304.representativesPart
  coordinates := points26304
  checked := coordinatesOfList Representatives26304.representativesPart points26304 (by checked_rfl)
/-- The data at page 26336 of the chunked certificate array. -/
def page26336 : RepresentativePage block root flagsPresent where
  representatives := Representatives26336.representativesPart
  coordinates := points26336
  checked := coordinatesOfList Representatives26336.representativesPart points26336 (by checked_rfl)
/-- The data at page 26368 of the chunked certificate array. -/
def page26368 : RepresentativePage block root flagsPresent where
  representatives := Representatives26368.representativesPart
  coordinates := points26368
  checked := coordinatesOfList Representatives26368.representativesPart points26368 (by checked_rfl)
/-- The data at page 26400 of the chunked certificate array. -/
def page26400 : RepresentativePage block root flagsPresent where
  representatives := Representatives26400.representativesPart
  coordinates := points26400
  checked := coordinatesOfList Representatives26400.representativesPart points26400 (by checked_rfl)
/-- The data at page 26432 of the chunked certificate array. -/
def page26432 : RepresentativePage block root flagsPresent where
  representatives := Representatives26432.representativesPart
  coordinates := points26432
  checked := coordinatesOfList Representatives26432.representativesPart points26432 (by checked_rfl)
/-- The data at page 26464 of the chunked certificate array. -/
def page26464 : RepresentativePage block root flagsPresent where
  representatives := Representatives26464.representativesPart
  coordinates := points26464
  checked := coordinatesOfList Representatives26464.representativesPart points26464 (by checked_rfl)
/-- The data at page 26496 of the chunked certificate array. -/
def page26496 : RepresentativePage block root flagsPresent where
  representatives := Representatives26496.representativesPart
  coordinates := points26496
  checked := coordinatesOfList Representatives26496.representativesPart points26496 (by checked_rfl)
/-- The data at page 26528 of the chunked certificate array. -/
def page26528 : RepresentativePage block root flagsPresent where
  representatives := Representatives26528.representativesPart
  coordinates := points26528
  checked := coordinatesOfList Representatives26528.representativesPart points26528 (by checked_rfl)
/-- The data at page 26560 of the chunked certificate array. -/
def page26560 : RepresentativePage block root flagsPresent where
  representatives := Representatives26560.representativesPart
  coordinates := points26560
  checked := coordinatesOfList Representatives26560.representativesPart points26560 (by checked_rfl)
/-- The data at page 26592 of the chunked certificate array. -/
def page26592 : RepresentativePage block root flagsPresent where
  representatives := Representatives26592.representativesPart
  coordinates := points26592
  checked := coordinatesOfList Representatives26592.representativesPart points26592 (by checked_rfl)

/-- The checked representative pages from 24576 to 26592, in row order. -/
def pagesFrom24576 : Array (RepresentativePage block root flagsPresent) :=
  #[page24576, page24608, page24640, page24672, page24704, page24736, page24768, page24800,
    page24832, page24864, page24896, page24928, page24960, page24992, page25024, page25056,
    page25088, page25120, page25152, page25184, page25216, page25248, page25280, page25312,
    page25344, page25376, page25408, page25440, page25472, page25504, page25536, page25568,
    page25600, page25632, page25664, page25696, page25728, page25760, page25792, page25824,
    page25856, page25888, page25920, page25952, page25984, page26016, page26048, page26080,
    page26112, page26144, page26176, page26208, page26240, page26272, page26304, page26336,
    page26368, page26400, page26432, page26464, page26496, page26528, page26560, page26592]

theorem coordinatesFrom24576 :
    pagesFrom24576.map (fun page => page.coordinates) = numericFrom24576 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block345

end
