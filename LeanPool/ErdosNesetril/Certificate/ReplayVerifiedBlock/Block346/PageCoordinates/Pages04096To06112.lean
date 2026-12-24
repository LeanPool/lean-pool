/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block346.PageCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock346.B0035
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock346.B0039
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock346.B0045
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 128 through 191 of block 346. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block346

open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The data at page 4096 of the chunked certificate array. -/
def page4096 : RepresentativePage block root flagsPresent where
  representatives := Representatives4096.representativesPart
  coordinates := points4096
  checked := coordinatesOfList Representatives4096.representativesPart points4096 (by checked_rfl)
/-- The data at page 4128 of the chunked certificate array. -/
def page4128 : RepresentativePage block root flagsPresent where
  representatives := Representatives4128.representativesPart
  coordinates := points4128
  checked := coordinatesOfList Representatives4128.representativesPart points4128 (by checked_rfl)
/-- The data at page 4160 of the chunked certificate array. -/
def page4160 : RepresentativePage block root flagsPresent where
  representatives := Representatives4160.representativesPart
  coordinates := points4160
  checked := coordinatesOfList Representatives4160.representativesPart points4160 (by checked_rfl)
/-- The data at page 4192 of the chunked certificate array. -/
def page4192 : RepresentativePage block root flagsPresent where
  representatives := Representatives4192.representativesPart
  coordinates := points4192
  checked := coordinatesOfList Representatives4192.representativesPart points4192 (by checked_rfl)
/-- The data at page 4224 of the chunked certificate array. -/
def page4224 : RepresentativePage block root flagsPresent where
  representatives := Representatives4224.representativesPart
  coordinates := points4224
  checked := coordinatesOfList Representatives4224.representativesPart points4224 (by checked_rfl)
/-- The data at page 4256 of the chunked certificate array. -/
def page4256 : RepresentativePage block root flagsPresent where
  representatives := Representatives4256.representativesPart
  coordinates := points4256
  checked := coordinatesOfList Representatives4256.representativesPart points4256 (by checked_rfl)
/-- The data at page 4288 of the chunked certificate array. -/
def page4288 : RepresentativePage block root flagsPresent where
  representatives := Representatives4288.representativesPart
  coordinates := points4288
  checked := coordinatesOfList Representatives4288.representativesPart points4288 (by checked_rfl)
/-- The data at page 4320 of the chunked certificate array. -/
def page4320 : RepresentativePage block root flagsPresent where
  representatives := Representatives4320.representativesPart
  coordinates := points4320
  checked := coordinatesOfList Representatives4320.representativesPart points4320 (by checked_rfl)
/-- The data at page 4352 of the chunked certificate array. -/
def page4352 : RepresentativePage block root flagsPresent where
  representatives := Representatives4352.representativesPart
  coordinates := points4352
  checked := coordinatesOfList Representatives4352.representativesPart points4352 (by checked_rfl)
/-- The data at page 4384 of the chunked certificate array. -/
def page4384 : RepresentativePage block root flagsPresent where
  representatives := Representatives4384.representativesPart
  coordinates := points4384
  checked := coordinatesOfList Representatives4384.representativesPart points4384 (by checked_rfl)
/-- The data at page 4416 of the chunked certificate array. -/
def page4416 : RepresentativePage block root flagsPresent where
  representatives := Representatives4416.representativesPart
  coordinates := points4416
  checked := coordinatesOfList Representatives4416.representativesPart points4416 (by checked_rfl)
/-- The data at page 4448 of the chunked certificate array. -/
def page4448 : RepresentativePage block root flagsPresent where
  representatives := Representatives4448.representativesPart
  coordinates := points4448
  checked := coordinatesOfList Representatives4448.representativesPart points4448 (by checked_rfl)
/-- The data at page 4480 of the chunked certificate array. -/
def page4480 : RepresentativePage block root flagsPresent where
  representatives := Representatives4480.representativesPart
  coordinates := points4480
  checked := coordinatesOfList Representatives4480.representativesPart points4480 (by checked_rfl)
/-- The data at page 4512 of the chunked certificate array. -/
def page4512 : RepresentativePage block root flagsPresent where
  representatives := Representatives4512.representativesPart
  coordinates := points4512
  checked := coordinatesOfList Representatives4512.representativesPart points4512 (by checked_rfl)
/-- The data at page 4544 of the chunked certificate array. -/
def page4544 : RepresentativePage block root flagsPresent where
  representatives := Representatives4544.representativesPart
  coordinates := points4544
  checked := coordinatesOfList Representatives4544.representativesPart points4544 (by checked_rfl)
/-- The data at page 4576 of the chunked certificate array. -/
def page4576 : RepresentativePage block root flagsPresent where
  representatives := Representatives4576.representativesPart
  coordinates := points4576
  checked := coordinatesOfList Representatives4576.representativesPart points4576 (by checked_rfl)
/-- The data at page 4608 of the chunked certificate array. -/
def page4608 : RepresentativePage block root flagsPresent where
  representatives := Representatives4608.representativesPart
  coordinates := points4608
  checked := coordinatesOfList Representatives4608.representativesPart points4608 (by checked_rfl)
/-- The data at page 4640 of the chunked certificate array. -/
def page4640 : RepresentativePage block root flagsPresent where
  representatives := Representatives4640.representativesPart
  coordinates := points4640
  checked := coordinatesOfList Representatives4640.representativesPart points4640 (by checked_rfl)
/-- The data at page 4672 of the chunked certificate array. -/
def page4672 : RepresentativePage block root flagsPresent where
  representatives := Representatives4672.representativesPart
  coordinates := points4672
  checked := coordinatesOfList Representatives4672.representativesPart points4672 (by checked_rfl)
/-- The data at page 4704 of the chunked certificate array. -/
def page4704 : RepresentativePage block root flagsPresent where
  representatives := Representatives4704.representativesPart
  coordinates := points4704
  checked := coordinatesOfList Representatives4704.representativesPart points4704 (by checked_rfl)
/-- The data at page 4736 of the chunked certificate array. -/
def page4736 : RepresentativePage block root flagsPresent where
  representatives := Representatives4736.representativesPart
  coordinates := points4736
  checked := coordinatesOfList Representatives4736.representativesPart points4736 (by checked_rfl)
/-- The data at page 4768 of the chunked certificate array. -/
def page4768 : RepresentativePage block root flagsPresent where
  representatives := Representatives4768.representativesPart
  coordinates := points4768
  checked := coordinatesOfList Representatives4768.representativesPart points4768 (by checked_rfl)
/-- The data at page 4800 of the chunked certificate array. -/
def page4800 : RepresentativePage block root flagsPresent where
  representatives := Representatives4800.representativesPart
  coordinates := points4800
  checked := coordinatesOfList Representatives4800.representativesPart points4800 (by checked_rfl)
/-- The data at page 4832 of the chunked certificate array. -/
def page4832 : RepresentativePage block root flagsPresent where
  representatives := Representatives4832.representativesPart
  coordinates := points4832
  checked := coordinatesOfList Representatives4832.representativesPart points4832 (by checked_rfl)
/-- The data at page 4864 of the chunked certificate array. -/
def page4864 : RepresentativePage block root flagsPresent where
  representatives := Representatives4864.representativesPart
  coordinates := points4864
  checked := coordinatesOfList Representatives4864.representativesPart points4864 (by checked_rfl)
/-- The data at page 4896 of the chunked certificate array. -/
def page4896 : RepresentativePage block root flagsPresent where
  representatives := Representatives4896.representativesPart
  coordinates := points4896
  checked := coordinatesOfList Representatives4896.representativesPart points4896 (by checked_rfl)
/-- The data at page 4928 of the chunked certificate array. -/
def page4928 : RepresentativePage block root flagsPresent where
  representatives := Representatives4928.representativesPart
  coordinates := points4928
  checked := coordinatesOfList Representatives4928.representativesPart points4928 (by checked_rfl)
/-- The data at page 4960 of the chunked certificate array. -/
def page4960 : RepresentativePage block root flagsPresent where
  representatives := Representatives4960.representativesPart
  coordinates := points4960
  checked := coordinatesOfList Representatives4960.representativesPart points4960 (by checked_rfl)
/-- The data at page 4992 of the chunked certificate array. -/
def page4992 : RepresentativePage block root flagsPresent where
  representatives := Representatives4992.representativesPart
  coordinates := points4992
  checked := coordinatesOfList Representatives4992.representativesPart points4992 (by checked_rfl)
/-- The data at page 5024 of the chunked certificate array. -/
def page5024 : RepresentativePage block root flagsPresent where
  representatives := Representatives5024.representativesPart
  coordinates := points5024
  checked := coordinatesOfList Representatives5024.representativesPart points5024 (by checked_rfl)
/-- The data at page 5056 of the chunked certificate array. -/
def page5056 : RepresentativePage block root flagsPresent where
  representatives := Representatives5056.representativesPart
  coordinates := points5056
  checked := coordinatesOfList Representatives5056.representativesPart points5056 (by checked_rfl)
/-- The data at page 5088 of the chunked certificate array. -/
def page5088 : RepresentativePage block root flagsPresent where
  representatives := Representatives5088.representativesPart
  coordinates := points5088
  checked := coordinatesOfList Representatives5088.representativesPart points5088 (by checked_rfl)
/-- The data at page 5120 of the chunked certificate array. -/
def page5120 : RepresentativePage block root flagsPresent where
  representatives := Representatives5120.representativesPart
  coordinates := points5120
  checked := coordinatesOfList Representatives5120.representativesPart points5120 (by checked_rfl)
/-- The data at page 5152 of the chunked certificate array. -/
def page5152 : RepresentativePage block root flagsPresent where
  representatives := Representatives5152.representativesPart
  coordinates := points5152
  checked := coordinatesOfList Representatives5152.representativesPart points5152 (by checked_rfl)
/-- The data at page 5184 of the chunked certificate array. -/
def page5184 : RepresentativePage block root flagsPresent where
  representatives := Representatives5184.representativesPart
  coordinates := points5184
  checked := coordinatesOfList Representatives5184.representativesPart points5184 (by checked_rfl)
/-- The data at page 5216 of the chunked certificate array. -/
def page5216 : RepresentativePage block root flagsPresent where
  representatives := Representatives5216.representativesPart
  coordinates := points5216
  checked := coordinatesOfList Representatives5216.representativesPart points5216 (by checked_rfl)
/-- The data at page 5248 of the chunked certificate array. -/
def page5248 : RepresentativePage block root flagsPresent where
  representatives := Representatives5248.representativesPart
  coordinates := points5248
  checked := coordinatesOfList Representatives5248.representativesPart points5248 (by checked_rfl)
/-- The data at page 5280 of the chunked certificate array. -/
def page5280 : RepresentativePage block root flagsPresent where
  representatives := Representatives5280.representativesPart
  coordinates := points5280
  checked := coordinatesOfList Representatives5280.representativesPart points5280 (by checked_rfl)
/-- The data at page 5312 of the chunked certificate array. -/
def page5312 : RepresentativePage block root flagsPresent where
  representatives := Representatives5312.representativesPart
  coordinates := points5312
  checked := coordinatesOfList Representatives5312.representativesPart points5312 (by checked_rfl)
/-- The data at page 5344 of the chunked certificate array. -/
def page5344 : RepresentativePage block root flagsPresent where
  representatives := Representatives5344.representativesPart
  coordinates := points5344
  checked := coordinatesOfList Representatives5344.representativesPart points5344 (by checked_rfl)
/-- The data at page 5376 of the chunked certificate array. -/
def page5376 : RepresentativePage block root flagsPresent where
  representatives := Representatives5376.representativesPart
  coordinates := points5376
  checked := coordinatesOfList Representatives5376.representativesPart points5376 (by checked_rfl)
/-- The data at page 5408 of the chunked certificate array. -/
def page5408 : RepresentativePage block root flagsPresent where
  representatives := Representatives5408.representativesPart
  coordinates := points5408
  checked := coordinatesOfList Representatives5408.representativesPart points5408 (by checked_rfl)
/-- The data at page 5440 of the chunked certificate array. -/
def page5440 : RepresentativePage block root flagsPresent where
  representatives := Representatives5440.representativesPart
  coordinates := points5440
  checked := coordinatesOfList Representatives5440.representativesPart points5440 (by checked_rfl)
/-- The data at page 5472 of the chunked certificate array. -/
def page5472 : RepresentativePage block root flagsPresent where
  representatives := Representatives5472.representativesPart
  coordinates := points5472
  checked := coordinatesOfList Representatives5472.representativesPart points5472 (by checked_rfl)
/-- The data at page 5504 of the chunked certificate array. -/
def page5504 : RepresentativePage block root flagsPresent where
  representatives := Representatives5504.representativesPart
  coordinates := points5504
  checked := coordinatesOfList Representatives5504.representativesPart points5504 (by checked_rfl)
/-- The data at page 5536 of the chunked certificate array. -/
def page5536 : RepresentativePage block root flagsPresent where
  representatives := Representatives5536.representativesPart
  coordinates := points5536
  checked := coordinatesOfList Representatives5536.representativesPart points5536 (by checked_rfl)
/-- The data at page 5568 of the chunked certificate array. -/
def page5568 : RepresentativePage block root flagsPresent where
  representatives := Representatives5568.representativesPart
  coordinates := points5568
  checked := coordinatesOfList Representatives5568.representativesPart points5568 (by checked_rfl)
/-- The data at page 5600 of the chunked certificate array. -/
def page5600 : RepresentativePage block root flagsPresent where
  representatives := Representatives5600.representativesPart
  coordinates := points5600
  checked := coordinatesOfList Representatives5600.representativesPart points5600 (by checked_rfl)
/-- The data at page 5632 of the chunked certificate array. -/
def page5632 : RepresentativePage block root flagsPresent where
  representatives := Representatives5632.representativesPart
  coordinates := points5632
  checked := coordinatesOfList Representatives5632.representativesPart points5632 (by checked_rfl)
/-- The data at page 5664 of the chunked certificate array. -/
def page5664 : RepresentativePage block root flagsPresent where
  representatives := Representatives5664.representativesPart
  coordinates := points5664
  checked := coordinatesOfList Representatives5664.representativesPart points5664 (by checked_rfl)
/-- The data at page 5696 of the chunked certificate array. -/
def page5696 : RepresentativePage block root flagsPresent where
  representatives := Representatives5696.representativesPart
  coordinates := points5696
  checked := coordinatesOfList Representatives5696.representativesPart points5696 (by checked_rfl)
/-- The data at page 5728 of the chunked certificate array. -/
def page5728 : RepresentativePage block root flagsPresent where
  representatives := Representatives5728.representativesPart
  coordinates := points5728
  checked := coordinatesOfList Representatives5728.representativesPart points5728 (by checked_rfl)
/-- The data at page 5760 of the chunked certificate array. -/
def page5760 : RepresentativePage block root flagsPresent where
  representatives := Representatives5760.representativesPart
  coordinates := points5760
  checked := coordinatesOfList Representatives5760.representativesPart points5760 (by checked_rfl)
/-- The data at page 5792 of the chunked certificate array. -/
def page5792 : RepresentativePage block root flagsPresent where
  representatives := Representatives5792.representativesPart
  coordinates := points5792
  checked := coordinatesOfList Representatives5792.representativesPart points5792 (by checked_rfl)
/-- The data at page 5824 of the chunked certificate array. -/
def page5824 : RepresentativePage block root flagsPresent where
  representatives := Representatives5824.representativesPart
  coordinates := points5824
  checked := coordinatesOfList Representatives5824.representativesPart points5824 (by checked_rfl)
/-- The data at page 5856 of the chunked certificate array. -/
def page5856 : RepresentativePage block root flagsPresent where
  representatives := Representatives5856.representativesPart
  coordinates := points5856
  checked := coordinatesOfList Representatives5856.representativesPart points5856 (by checked_rfl)
/-- The data at page 5888 of the chunked certificate array. -/
def page5888 : RepresentativePage block root flagsPresent where
  representatives := Representatives5888.representativesPart
  coordinates := points5888
  checked := coordinatesOfList Representatives5888.representativesPart points5888 (by checked_rfl)
/-- The data at page 5920 of the chunked certificate array. -/
def page5920 : RepresentativePage block root flagsPresent where
  representatives := Representatives5920.representativesPart
  coordinates := points5920
  checked := coordinatesOfList Representatives5920.representativesPart points5920 (by checked_rfl)
/-- The data at page 5952 of the chunked certificate array. -/
def page5952 : RepresentativePage block root flagsPresent where
  representatives := Representatives5952.representativesPart
  coordinates := points5952
  checked := coordinatesOfList Representatives5952.representativesPart points5952 (by checked_rfl)
/-- The data at page 5984 of the chunked certificate array. -/
def page5984 : RepresentativePage block root flagsPresent where
  representatives := Representatives5984.representativesPart
  coordinates := points5984
  checked := coordinatesOfList Representatives5984.representativesPart points5984 (by checked_rfl)
/-- The data at page 6016 of the chunked certificate array. -/
def page6016 : RepresentativePage block root flagsPresent where
  representatives := Representatives6016.representativesPart
  coordinates := points6016
  checked := coordinatesOfList Representatives6016.representativesPart points6016 (by checked_rfl)
/-- The data at page 6048 of the chunked certificate array. -/
def page6048 : RepresentativePage block root flagsPresent where
  representatives := Representatives6048.representativesPart
  coordinates := points6048
  checked := coordinatesOfList Representatives6048.representativesPart points6048 (by checked_rfl)
/-- The data at page 6080 of the chunked certificate array. -/
def page6080 : RepresentativePage block root flagsPresent where
  representatives := Representatives6080.representativesPart
  coordinates := points6080
  checked := coordinatesOfList Representatives6080.representativesPart points6080 (by checked_rfl)
/-- The data at page 6112 of the chunked certificate array. -/
def page6112 : RepresentativePage block root flagsPresent where
  representatives := Representatives6112.representativesPart
  coordinates := points6112
  checked := coordinatesOfList Representatives6112.representativesPart points6112 (by checked_rfl)

/-- The checked representative pages from 4096 to 6112, in row order. -/
def pagesFrom4096 : Array (RepresentativePage block root flagsPresent) :=
  #[page4096, page4128, page4160, page4192, page4224, page4256, page4288, page4320, page4352,
    page4384, page4416, page4448, page4480, page4512, page4544, page4576, page4608, page4640,
    page4672, page4704, page4736, page4768, page4800, page4832, page4864, page4896, page4928,
    page4960, page4992, page5024, page5056, page5088, page5120, page5152, page5184, page5216,
    page5248, page5280, page5312, page5344, page5376, page5408, page5440, page5472, page5504,
    page5536, page5568, page5600, page5632, page5664, page5696, page5728, page5760, page5792,
    page5824, page5856, page5888, page5920, page5952, page5984, page6016, page6048, page6080,
    page6112]

/-- The numerical coordinates from pages 4096 to 6112, in the same order. -/
def numericFrom4096 : Array (Array (ℕ × ℕ)) :=
  #[points4096, points4128, points4160, points4192, points4224, points4256, points4288, points4320,
    points4352, points4384, points4416, points4448, points4480, points4512, points4544, points4576,
    points4608, points4640, points4672, points4704, points4736, points4768, points4800, points4832,
    points4864, points4896, points4928, points4960, points4992, points5024, points5056, points5088,
    points5120, points5152, points5184, points5216, points5248, points5280, points5312, points5344,
    points5376, points5408, points5440, points5472, points5504, points5536, points5568, points5600,
    points5632, points5664, points5696, points5728, points5760, points5792, points5824, points5856,
    points5888, points5920, points5952, points5984, points6016, points6048, points6080, points6112]

theorem coordinatesFrom4096 :
    pagesFrom4096.map (fun page => page.coordinates) = numericFrom4096 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block346

end
