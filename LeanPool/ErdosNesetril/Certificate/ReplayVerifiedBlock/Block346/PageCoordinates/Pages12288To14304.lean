/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block346.PageCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock346.B0013
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock346.B0017
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock346.B0021
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 384 through 447 of block 346. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block346

open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The data at page 12288 of the chunked certificate array. -/
def page12288 : RepresentativePage block root flagsPresent where
  representatives := Representatives12288.representativesPart
  coordinates := points12288
  checked := coordinatesOfList Representatives12288.representativesPart points12288 (by checked_rfl)
/-- The data at page 12320 of the chunked certificate array. -/
def page12320 : RepresentativePage block root flagsPresent where
  representatives := Representatives12320.representativesPart
  coordinates := points12320
  checked := coordinatesOfList Representatives12320.representativesPart points12320 (by checked_rfl)
/-- The data at page 12352 of the chunked certificate array. -/
def page12352 : RepresentativePage block root flagsPresent where
  representatives := Representatives12352.representativesPart
  coordinates := points12352
  checked := coordinatesOfList Representatives12352.representativesPart points12352 (by checked_rfl)
/-- The data at page 12384 of the chunked certificate array. -/
def page12384 : RepresentativePage block root flagsPresent where
  representatives := Representatives12384.representativesPart
  coordinates := points12384
  checked := coordinatesOfList Representatives12384.representativesPart points12384 (by checked_rfl)
/-- The data at page 12416 of the chunked certificate array. -/
def page12416 : RepresentativePage block root flagsPresent where
  representatives := Representatives12416.representativesPart
  coordinates := points12416
  checked := coordinatesOfList Representatives12416.representativesPart points12416 (by checked_rfl)
/-- The data at page 12448 of the chunked certificate array. -/
def page12448 : RepresentativePage block root flagsPresent where
  representatives := Representatives12448.representativesPart
  coordinates := points12448
  checked := coordinatesOfList Representatives12448.representativesPart points12448 (by checked_rfl)
/-- The data at page 12480 of the chunked certificate array. -/
def page12480 : RepresentativePage block root flagsPresent where
  representatives := Representatives12480.representativesPart
  coordinates := points12480
  checked := coordinatesOfList Representatives12480.representativesPart points12480 (by checked_rfl)
/-- The data at page 12512 of the chunked certificate array. -/
def page12512 : RepresentativePage block root flagsPresent where
  representatives := Representatives12512.representativesPart
  coordinates := points12512
  checked := coordinatesOfList Representatives12512.representativesPart points12512 (by checked_rfl)
/-- The data at page 12544 of the chunked certificate array. -/
def page12544 : RepresentativePage block root flagsPresent where
  representatives := Representatives12544.representativesPart
  coordinates := points12544
  checked := coordinatesOfList Representatives12544.representativesPart points12544 (by checked_rfl)
/-- The data at page 12576 of the chunked certificate array. -/
def page12576 : RepresentativePage block root flagsPresent where
  representatives := Representatives12576.representativesPart
  coordinates := points12576
  checked := coordinatesOfList Representatives12576.representativesPart points12576 (by checked_rfl)
/-- The data at page 12608 of the chunked certificate array. -/
def page12608 : RepresentativePage block root flagsPresent where
  representatives := Representatives12608.representativesPart
  coordinates := points12608
  checked := coordinatesOfList Representatives12608.representativesPart points12608 (by checked_rfl)
/-- The data at page 12640 of the chunked certificate array. -/
def page12640 : RepresentativePage block root flagsPresent where
  representatives := Representatives12640.representativesPart
  coordinates := points12640
  checked := coordinatesOfList Representatives12640.representativesPart points12640 (by checked_rfl)
/-- The data at page 12672 of the chunked certificate array. -/
def page12672 : RepresentativePage block root flagsPresent where
  representatives := Representatives12672.representativesPart
  coordinates := points12672
  checked := coordinatesOfList Representatives12672.representativesPart points12672 (by checked_rfl)
/-- The data at page 12704 of the chunked certificate array. -/
def page12704 : RepresentativePage block root flagsPresent where
  representatives := Representatives12704.representativesPart
  coordinates := points12704
  checked := coordinatesOfList Representatives12704.representativesPart points12704 (by checked_rfl)
/-- The data at page 12736 of the chunked certificate array. -/
def page12736 : RepresentativePage block root flagsPresent where
  representatives := Representatives12736.representativesPart
  coordinates := points12736
  checked := coordinatesOfList Representatives12736.representativesPart points12736 (by checked_rfl)
/-- The data at page 12768 of the chunked certificate array. -/
def page12768 : RepresentativePage block root flagsPresent where
  representatives := Representatives12768.representativesPart
  coordinates := points12768
  checked := coordinatesOfList Representatives12768.representativesPart points12768 (by checked_rfl)
/-- The data at page 12800 of the chunked certificate array. -/
def page12800 : RepresentativePage block root flagsPresent where
  representatives := Representatives12800.representativesPart
  coordinates := points12800
  checked := coordinatesOfList Representatives12800.representativesPart points12800 (by checked_rfl)
/-- The data at page 12832 of the chunked certificate array. -/
def page12832 : RepresentativePage block root flagsPresent where
  representatives := Representatives12832.representativesPart
  coordinates := points12832
  checked := coordinatesOfList Representatives12832.representativesPart points12832 (by checked_rfl)
/-- The data at page 12864 of the chunked certificate array. -/
def page12864 : RepresentativePage block root flagsPresent where
  representatives := Representatives12864.representativesPart
  coordinates := points12864
  checked := coordinatesOfList Representatives12864.representativesPart points12864 (by checked_rfl)
/-- The data at page 12896 of the chunked certificate array. -/
def page12896 : RepresentativePage block root flagsPresent where
  representatives := Representatives12896.representativesPart
  coordinates := points12896
  checked := coordinatesOfList Representatives12896.representativesPart points12896 (by checked_rfl)
/-- The data at page 12928 of the chunked certificate array. -/
def page12928 : RepresentativePage block root flagsPresent where
  representatives := Representatives12928.representativesPart
  coordinates := points12928
  checked := coordinatesOfList Representatives12928.representativesPart points12928 (by checked_rfl)
/-- The data at page 12960 of the chunked certificate array. -/
def page12960 : RepresentativePage block root flagsPresent where
  representatives := Representatives12960.representativesPart
  coordinates := points12960
  checked := coordinatesOfList Representatives12960.representativesPart points12960 (by checked_rfl)
/-- The data at page 12992 of the chunked certificate array. -/
def page12992 : RepresentativePage block root flagsPresent where
  representatives := Representatives12992.representativesPart
  coordinates := points12992
  checked := coordinatesOfList Representatives12992.representativesPart points12992 (by checked_rfl)
/-- The data at page 13024 of the chunked certificate array. -/
def page13024 : RepresentativePage block root flagsPresent where
  representatives := Representatives13024.representativesPart
  coordinates := points13024
  checked := coordinatesOfList Representatives13024.representativesPart points13024 (by checked_rfl)
/-- The data at page 13056 of the chunked certificate array. -/
def page13056 : RepresentativePage block root flagsPresent where
  representatives := Representatives13056.representativesPart
  coordinates := points13056
  checked := coordinatesOfList Representatives13056.representativesPart points13056 (by checked_rfl)
/-- The data at page 13088 of the chunked certificate array. -/
def page13088 : RepresentativePage block root flagsPresent where
  representatives := Representatives13088.representativesPart
  coordinates := points13088
  checked := coordinatesOfList Representatives13088.representativesPart points13088 (by checked_rfl)
/-- The data at page 13120 of the chunked certificate array. -/
def page13120 : RepresentativePage block root flagsPresent where
  representatives := Representatives13120.representativesPart
  coordinates := points13120
  checked := coordinatesOfList Representatives13120.representativesPart points13120 (by checked_rfl)
/-- The data at page 13152 of the chunked certificate array. -/
def page13152 : RepresentativePage block root flagsPresent where
  representatives := Representatives13152.representativesPart
  coordinates := points13152
  checked := coordinatesOfList Representatives13152.representativesPart points13152 (by checked_rfl)
/-- The data at page 13184 of the chunked certificate array. -/
def page13184 : RepresentativePage block root flagsPresent where
  representatives := Representatives13184.representativesPart
  coordinates := points13184
  checked := coordinatesOfList Representatives13184.representativesPart points13184 (by checked_rfl)
/-- The data at page 13216 of the chunked certificate array. -/
def page13216 : RepresentativePage block root flagsPresent where
  representatives := Representatives13216.representativesPart
  coordinates := points13216
  checked := coordinatesOfList Representatives13216.representativesPart points13216 (by checked_rfl)
/-- The data at page 13248 of the chunked certificate array. -/
def page13248 : RepresentativePage block root flagsPresent where
  representatives := Representatives13248.representativesPart
  coordinates := points13248
  checked := coordinatesOfList Representatives13248.representativesPart points13248 (by checked_rfl)
/-- The data at page 13280 of the chunked certificate array. -/
def page13280 : RepresentativePage block root flagsPresent where
  representatives := Representatives13280.representativesPart
  coordinates := points13280
  checked := coordinatesOfList Representatives13280.representativesPart points13280 (by checked_rfl)
/-- The data at page 13312 of the chunked certificate array. -/
def page13312 : RepresentativePage block root flagsPresent where
  representatives := Representatives13312.representativesPart
  coordinates := points13312
  checked := coordinatesOfList Representatives13312.representativesPart points13312 (by checked_rfl)
/-- The data at page 13344 of the chunked certificate array. -/
def page13344 : RepresentativePage block root flagsPresent where
  representatives := Representatives13344.representativesPart
  coordinates := points13344
  checked := coordinatesOfList Representatives13344.representativesPart points13344 (by checked_rfl)
/-- The data at page 13376 of the chunked certificate array. -/
def page13376 : RepresentativePage block root flagsPresent where
  representatives := Representatives13376.representativesPart
  coordinates := points13376
  checked := coordinatesOfList Representatives13376.representativesPart points13376 (by checked_rfl)
/-- The data at page 13408 of the chunked certificate array. -/
def page13408 : RepresentativePage block root flagsPresent where
  representatives := Representatives13408.representativesPart
  coordinates := points13408
  checked := coordinatesOfList Representatives13408.representativesPart points13408 (by checked_rfl)
/-- The data at page 13440 of the chunked certificate array. -/
def page13440 : RepresentativePage block root flagsPresent where
  representatives := Representatives13440.representativesPart
  coordinates := points13440
  checked := coordinatesOfList Representatives13440.representativesPart points13440 (by checked_rfl)
/-- The data at page 13472 of the chunked certificate array. -/
def page13472 : RepresentativePage block root flagsPresent where
  representatives := Representatives13472.representativesPart
  coordinates := points13472
  checked := coordinatesOfList Representatives13472.representativesPart points13472 (by checked_rfl)
/-- The data at page 13504 of the chunked certificate array. -/
def page13504 : RepresentativePage block root flagsPresent where
  representatives := Representatives13504.representativesPart
  coordinates := points13504
  checked := coordinatesOfList Representatives13504.representativesPart points13504 (by checked_rfl)
/-- The data at page 13536 of the chunked certificate array. -/
def page13536 : RepresentativePage block root flagsPresent where
  representatives := Representatives13536.representativesPart
  coordinates := points13536
  checked := coordinatesOfList Representatives13536.representativesPart points13536 (by checked_rfl)
/-- The data at page 13568 of the chunked certificate array. -/
def page13568 : RepresentativePage block root flagsPresent where
  representatives := Representatives13568.representativesPart
  coordinates := points13568
  checked := coordinatesOfList Representatives13568.representativesPart points13568 (by checked_rfl)
/-- The data at page 13600 of the chunked certificate array. -/
def page13600 : RepresentativePage block root flagsPresent where
  representatives := Representatives13600.representativesPart
  coordinates := points13600
  checked := coordinatesOfList Representatives13600.representativesPart points13600 (by checked_rfl)
/-- The data at page 13632 of the chunked certificate array. -/
def page13632 : RepresentativePage block root flagsPresent where
  representatives := Representatives13632.representativesPart
  coordinates := points13632
  checked := coordinatesOfList Representatives13632.representativesPart points13632 (by checked_rfl)
/-- The data at page 13664 of the chunked certificate array. -/
def page13664 : RepresentativePage block root flagsPresent where
  representatives := Representatives13664.representativesPart
  coordinates := points13664
  checked := coordinatesOfList Representatives13664.representativesPart points13664 (by checked_rfl)
/-- The data at page 13696 of the chunked certificate array. -/
def page13696 : RepresentativePage block root flagsPresent where
  representatives := Representatives13696.representativesPart
  coordinates := points13696
  checked := coordinatesOfList Representatives13696.representativesPart points13696 (by checked_rfl)
/-- The data at page 13728 of the chunked certificate array. -/
def page13728 : RepresentativePage block root flagsPresent where
  representatives := Representatives13728.representativesPart
  coordinates := points13728
  checked := coordinatesOfList Representatives13728.representativesPart points13728 (by checked_rfl)
/-- The data at page 13760 of the chunked certificate array. -/
def page13760 : RepresentativePage block root flagsPresent where
  representatives := Representatives13760.representativesPart
  coordinates := points13760
  checked := coordinatesOfList Representatives13760.representativesPart points13760 (by checked_rfl)
/-- The data at page 13792 of the chunked certificate array. -/
def page13792 : RepresentativePage block root flagsPresent where
  representatives := Representatives13792.representativesPart
  coordinates := points13792
  checked := coordinatesOfList Representatives13792.representativesPart points13792 (by checked_rfl)
/-- The data at page 13824 of the chunked certificate array. -/
def page13824 : RepresentativePage block root flagsPresent where
  representatives := Representatives13824.representativesPart
  coordinates := points13824
  checked := coordinatesOfList Representatives13824.representativesPart points13824 (by checked_rfl)
/-- The data at page 13856 of the chunked certificate array. -/
def page13856 : RepresentativePage block root flagsPresent where
  representatives := Representatives13856.representativesPart
  coordinates := points13856
  checked := coordinatesOfList Representatives13856.representativesPart points13856 (by checked_rfl)
/-- The data at page 13888 of the chunked certificate array. -/
def page13888 : RepresentativePage block root flagsPresent where
  representatives := Representatives13888.representativesPart
  coordinates := points13888
  checked := coordinatesOfList Representatives13888.representativesPart points13888 (by checked_rfl)
/-- The data at page 13920 of the chunked certificate array. -/
def page13920 : RepresentativePage block root flagsPresent where
  representatives := Representatives13920.representativesPart
  coordinates := points13920
  checked := coordinatesOfList Representatives13920.representativesPart points13920 (by checked_rfl)
/-- The data at page 13952 of the chunked certificate array. -/
def page13952 : RepresentativePage block root flagsPresent where
  representatives := Representatives13952.representativesPart
  coordinates := points13952
  checked := coordinatesOfList Representatives13952.representativesPart points13952 (by checked_rfl)
/-- The data at page 13984 of the chunked certificate array. -/
def page13984 : RepresentativePage block root flagsPresent where
  representatives := Representatives13984.representativesPart
  coordinates := points13984
  checked := coordinatesOfList Representatives13984.representativesPart points13984 (by checked_rfl)
/-- The data at page 14016 of the chunked certificate array. -/
def page14016 : RepresentativePage block root flagsPresent where
  representatives := Representatives14016.representativesPart
  coordinates := points14016
  checked := coordinatesOfList Representatives14016.representativesPart points14016 (by checked_rfl)
/-- The data at page 14048 of the chunked certificate array. -/
def page14048 : RepresentativePage block root flagsPresent where
  representatives := Representatives14048.representativesPart
  coordinates := points14048
  checked := coordinatesOfList Representatives14048.representativesPart points14048 (by checked_rfl)
/-- The data at page 14080 of the chunked certificate array. -/
def page14080 : RepresentativePage block root flagsPresent where
  representatives := Representatives14080.representativesPart
  coordinates := points14080
  checked := coordinatesOfList Representatives14080.representativesPart points14080 (by checked_rfl)
/-- The data at page 14112 of the chunked certificate array. -/
def page14112 : RepresentativePage block root flagsPresent where
  representatives := Representatives14112.representativesPart
  coordinates := points14112
  checked := coordinatesOfList Representatives14112.representativesPart points14112 (by checked_rfl)
/-- The data at page 14144 of the chunked certificate array. -/
def page14144 : RepresentativePage block root flagsPresent where
  representatives := Representatives14144.representativesPart
  coordinates := points14144
  checked := coordinatesOfList Representatives14144.representativesPart points14144 (by checked_rfl)
/-- The data at page 14176 of the chunked certificate array. -/
def page14176 : RepresentativePage block root flagsPresent where
  representatives := Representatives14176.representativesPart
  coordinates := points14176
  checked := coordinatesOfList Representatives14176.representativesPart points14176 (by checked_rfl)
/-- The data at page 14208 of the chunked certificate array. -/
def page14208 : RepresentativePage block root flagsPresent where
  representatives := Representatives14208.representativesPart
  coordinates := points14208
  checked := coordinatesOfList Representatives14208.representativesPart points14208 (by checked_rfl)
/-- The data at page 14240 of the chunked certificate array. -/
def page14240 : RepresentativePage block root flagsPresent where
  representatives := Representatives14240.representativesPart
  coordinates := points14240
  checked := coordinatesOfList Representatives14240.representativesPart points14240 (by checked_rfl)
/-- The data at page 14272 of the chunked certificate array. -/
def page14272 : RepresentativePage block root flagsPresent where
  representatives := Representatives14272.representativesPart
  coordinates := points14272
  checked := coordinatesOfList Representatives14272.representativesPart points14272 (by checked_rfl)
/-- The data at page 14304 of the chunked certificate array. -/
def page14304 : RepresentativePage block root flagsPresent where
  representatives := Representatives14304.representativesPart
  coordinates := points14304
  checked := coordinatesOfList Representatives14304.representativesPart points14304 (by checked_rfl)

/-- The checked representative pages from 12288 to 14304, in row order. -/
def pagesFrom12288 : Array (RepresentativePage block root flagsPresent) :=
  #[page12288, page12320, page12352, page12384, page12416, page12448, page12480, page12512,
    page12544, page12576, page12608, page12640, page12672, page12704, page12736, page12768,
    page12800, page12832, page12864, page12896, page12928, page12960, page12992, page13024,
    page13056, page13088, page13120, page13152, page13184, page13216, page13248, page13280,
    page13312, page13344, page13376, page13408, page13440, page13472, page13504, page13536,
    page13568, page13600, page13632, page13664, page13696, page13728, page13760, page13792,
    page13824, page13856, page13888, page13920, page13952, page13984, page14016, page14048,
    page14080, page14112, page14144, page14176, page14208, page14240, page14272, page14304]

/-- The numerical coordinates from pages 12288 to 14304, in the same order. -/
def numericFrom12288 : Array (Array (ℕ × ℕ)) :=
  #[points12288, points12320, points12352, points12384, points12416, points12448, points12480,
    points12512, points12544, points12576, points12608, points12640, points12672, points12704,
    points12736, points12768, points12800, points12832, points12864, points12896, points12928,
    points12960, points12992, points13024, points13056, points13088, points13120, points13152,
    points13184, points13216, points13248, points13280, points13312, points13344, points13376,
    points13408, points13440, points13472, points13504, points13536, points13568, points13600,
    points13632, points13664, points13696, points13728, points13760, points13792, points13824,
    points13856, points13888, points13920, points13952, points13984, points14016, points14048,
    points14080, points14112, points14144, points14176, points14208, points14240, points14272,
    points14304]

theorem coordinatesFrom12288 :
    pagesFrom12288.map (fun page => page.coordinates) = numericFrom12288 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block346

end
