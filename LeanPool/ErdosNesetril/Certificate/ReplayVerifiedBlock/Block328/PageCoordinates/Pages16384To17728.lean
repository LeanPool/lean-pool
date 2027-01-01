/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block328.PageCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock328.B0029
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock328.B0033
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock328.B0037
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 512 through 554 of block 328. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block328

open EN.Certificate.ReplayGluingRows.Block328 VerifiedFlagAction

/-- The data at page 16384 of the chunked certificate array. -/
def page16384 : RepresentativePage block root flagsPresent where
  representatives := Representatives16384.representativesPart
  coordinates := points16384
  checked := coordinatesOfList Representatives16384.representativesPart points16384 (by checked_rfl)
/-- The data at page 16416 of the chunked certificate array. -/
def page16416 : RepresentativePage block root flagsPresent where
  representatives := Representatives16416.representativesPart
  coordinates := points16416
  checked := coordinatesOfList Representatives16416.representativesPart points16416 (by checked_rfl)
/-- The data at page 16448 of the chunked certificate array. -/
def page16448 : RepresentativePage block root flagsPresent where
  representatives := Representatives16448.representativesPart
  coordinates := points16448
  checked := coordinatesOfList Representatives16448.representativesPart points16448 (by checked_rfl)
/-- The data at page 16480 of the chunked certificate array. -/
def page16480 : RepresentativePage block root flagsPresent where
  representatives := Representatives16480.representativesPart
  coordinates := points16480
  checked := coordinatesOfList Representatives16480.representativesPart points16480 (by checked_rfl)
/-- The data at page 16512 of the chunked certificate array. -/
def page16512 : RepresentativePage block root flagsPresent where
  representatives := Representatives16512.representativesPart
  coordinates := points16512
  checked := coordinatesOfList Representatives16512.representativesPart points16512 (by checked_rfl)
/-- The data at page 16544 of the chunked certificate array. -/
def page16544 : RepresentativePage block root flagsPresent where
  representatives := Representatives16544.representativesPart
  coordinates := points16544
  checked := coordinatesOfList Representatives16544.representativesPart points16544 (by checked_rfl)
/-- The data at page 16576 of the chunked certificate array. -/
def page16576 : RepresentativePage block root flagsPresent where
  representatives := Representatives16576.representativesPart
  coordinates := points16576
  checked := coordinatesOfList Representatives16576.representativesPart points16576 (by checked_rfl)
/-- The data at page 16608 of the chunked certificate array. -/
def page16608 : RepresentativePage block root flagsPresent where
  representatives := Representatives16608.representativesPart
  coordinates := points16608
  checked := coordinatesOfList Representatives16608.representativesPart points16608 (by checked_rfl)
/-- The data at page 16640 of the chunked certificate array. -/
def page16640 : RepresentativePage block root flagsPresent where
  representatives := Representatives16640.representativesPart
  coordinates := points16640
  checked := coordinatesOfList Representatives16640.representativesPart points16640 (by checked_rfl)
/-- The data at page 16672 of the chunked certificate array. -/
def page16672 : RepresentativePage block root flagsPresent where
  representatives := Representatives16672.representativesPart
  coordinates := points16672
  checked := coordinatesOfList Representatives16672.representativesPart points16672 (by checked_rfl)
/-- The data at page 16704 of the chunked certificate array. -/
def page16704 : RepresentativePage block root flagsPresent where
  representatives := Representatives16704.representativesPart
  coordinates := points16704
  checked := coordinatesOfList Representatives16704.representativesPart points16704 (by checked_rfl)
/-- The data at page 16736 of the chunked certificate array. -/
def page16736 : RepresentativePage block root flagsPresent where
  representatives := Representatives16736.representativesPart
  coordinates := points16736
  checked := coordinatesOfList Representatives16736.representativesPart points16736 (by checked_rfl)
/-- The data at page 16768 of the chunked certificate array. -/
def page16768 : RepresentativePage block root flagsPresent where
  representatives := Representatives16768.representativesPart
  coordinates := points16768
  checked := coordinatesOfList Representatives16768.representativesPart points16768 (by checked_rfl)
/-- The data at page 16800 of the chunked certificate array. -/
def page16800 : RepresentativePage block root flagsPresent where
  representatives := Representatives16800.representativesPart
  coordinates := points16800
  checked := coordinatesOfList Representatives16800.representativesPart points16800 (by checked_rfl)
/-- The data at page 16832 of the chunked certificate array. -/
def page16832 : RepresentativePage block root flagsPresent where
  representatives := Representatives16832.representativesPart
  coordinates := points16832
  checked := coordinatesOfList Representatives16832.representativesPart points16832 (by checked_rfl)
/-- The data at page 16864 of the chunked certificate array. -/
def page16864 : RepresentativePage block root flagsPresent where
  representatives := Representatives16864.representativesPart
  coordinates := points16864
  checked := coordinatesOfList Representatives16864.representativesPart points16864 (by checked_rfl)
/-- The data at page 16896 of the chunked certificate array. -/
def page16896 : RepresentativePage block root flagsPresent where
  representatives := Representatives16896.representativesPart
  coordinates := points16896
  checked := coordinatesOfList Representatives16896.representativesPart points16896 (by checked_rfl)
/-- The data at page 16928 of the chunked certificate array. -/
def page16928 : RepresentativePage block root flagsPresent where
  representatives := Representatives16928.representativesPart
  coordinates := points16928
  checked := coordinatesOfList Representatives16928.representativesPart points16928 (by checked_rfl)
/-- The data at page 16960 of the chunked certificate array. -/
def page16960 : RepresentativePage block root flagsPresent where
  representatives := Representatives16960.representativesPart
  coordinates := points16960
  checked := coordinatesOfList Representatives16960.representativesPart points16960 (by checked_rfl)
/-- The data at page 16992 of the chunked certificate array. -/
def page16992 : RepresentativePage block root flagsPresent where
  representatives := Representatives16992.representativesPart
  coordinates := points16992
  checked := coordinatesOfList Representatives16992.representativesPart points16992 (by checked_rfl)
/-- The data at page 17024 of the chunked certificate array. -/
def page17024 : RepresentativePage block root flagsPresent where
  representatives := Representatives17024.representativesPart
  coordinates := points17024
  checked := coordinatesOfList Representatives17024.representativesPart points17024 (by checked_rfl)
/-- The data at page 17056 of the chunked certificate array. -/
def page17056 : RepresentativePage block root flagsPresent where
  representatives := Representatives17056.representativesPart
  coordinates := points17056
  checked := coordinatesOfList Representatives17056.representativesPart points17056 (by checked_rfl)
/-- The data at page 17088 of the chunked certificate array. -/
def page17088 : RepresentativePage block root flagsPresent where
  representatives := Representatives17088.representativesPart
  coordinates := points17088
  checked := coordinatesOfList Representatives17088.representativesPart points17088 (by checked_rfl)
/-- The data at page 17120 of the chunked certificate array. -/
def page17120 : RepresentativePage block root flagsPresent where
  representatives := Representatives17120.representativesPart
  coordinates := points17120
  checked := coordinatesOfList Representatives17120.representativesPart points17120 (by checked_rfl)
/-- The data at page 17152 of the chunked certificate array. -/
def page17152 : RepresentativePage block root flagsPresent where
  representatives := Representatives17152.representativesPart
  coordinates := points17152
  checked := coordinatesOfList Representatives17152.representativesPart points17152 (by checked_rfl)
/-- The data at page 17184 of the chunked certificate array. -/
def page17184 : RepresentativePage block root flagsPresent where
  representatives := Representatives17184.representativesPart
  coordinates := points17184
  checked := coordinatesOfList Representatives17184.representativesPart points17184 (by checked_rfl)
/-- The data at page 17216 of the chunked certificate array. -/
def page17216 : RepresentativePage block root flagsPresent where
  representatives := Representatives17216.representativesPart
  coordinates := points17216
  checked := coordinatesOfList Representatives17216.representativesPart points17216 (by checked_rfl)
/-- The data at page 17248 of the chunked certificate array. -/
def page17248 : RepresentativePage block root flagsPresent where
  representatives := Representatives17248.representativesPart
  coordinates := points17248
  checked := coordinatesOfList Representatives17248.representativesPart points17248 (by checked_rfl)
/-- The data at page 17280 of the chunked certificate array. -/
def page17280 : RepresentativePage block root flagsPresent where
  representatives := Representatives17280.representativesPart
  coordinates := points17280
  checked := coordinatesOfList Representatives17280.representativesPart points17280 (by checked_rfl)
/-- The data at page 17312 of the chunked certificate array. -/
def page17312 : RepresentativePage block root flagsPresent where
  representatives := Representatives17312.representativesPart
  coordinates := points17312
  checked := coordinatesOfList Representatives17312.representativesPart points17312 (by checked_rfl)
/-- The data at page 17344 of the chunked certificate array. -/
def page17344 : RepresentativePage block root flagsPresent where
  representatives := Representatives17344.representativesPart
  coordinates := points17344
  checked := coordinatesOfList Representatives17344.representativesPart points17344 (by checked_rfl)
/-- The data at page 17376 of the chunked certificate array. -/
def page17376 : RepresentativePage block root flagsPresent where
  representatives := Representatives17376.representativesPart
  coordinates := points17376
  checked := coordinatesOfList Representatives17376.representativesPart points17376 (by checked_rfl)
/-- The data at page 17408 of the chunked certificate array. -/
def page17408 : RepresentativePage block root flagsPresent where
  representatives := Representatives17408.representativesPart
  coordinates := points17408
  checked := coordinatesOfList Representatives17408.representativesPart points17408 (by checked_rfl)
/-- The data at page 17440 of the chunked certificate array. -/
def page17440 : RepresentativePage block root flagsPresent where
  representatives := Representatives17440.representativesPart
  coordinates := points17440
  checked := coordinatesOfList Representatives17440.representativesPart points17440 (by checked_rfl)
/-- The data at page 17472 of the chunked certificate array. -/
def page17472 : RepresentativePage block root flagsPresent where
  representatives := Representatives17472.representativesPart
  coordinates := points17472
  checked := coordinatesOfList Representatives17472.representativesPart points17472 (by checked_rfl)
/-- The data at page 17504 of the chunked certificate array. -/
def page17504 : RepresentativePage block root flagsPresent where
  representatives := Representatives17504.representativesPart
  coordinates := points17504
  checked := coordinatesOfList Representatives17504.representativesPart points17504 (by checked_rfl)
/-- The data at page 17536 of the chunked certificate array. -/
def page17536 : RepresentativePage block root flagsPresent where
  representatives := Representatives17536.representativesPart
  coordinates := points17536
  checked := coordinatesOfList Representatives17536.representativesPart points17536 (by checked_rfl)
/-- The data at page 17568 of the chunked certificate array. -/
def page17568 : RepresentativePage block root flagsPresent where
  representatives := Representatives17568.representativesPart
  coordinates := points17568
  checked := coordinatesOfList Representatives17568.representativesPart points17568 (by checked_rfl)
/-- The data at page 17600 of the chunked certificate array. -/
def page17600 : RepresentativePage block root flagsPresent where
  representatives := Representatives17600.representativesPart
  coordinates := points17600
  checked := coordinatesOfList Representatives17600.representativesPart points17600 (by checked_rfl)
/-- The data at page 17632 of the chunked certificate array. -/
def page17632 : RepresentativePage block root flagsPresent where
  representatives := Representatives17632.representativesPart
  coordinates := points17632
  checked := coordinatesOfList Representatives17632.representativesPart points17632 (by checked_rfl)
/-- The data at page 17664 of the chunked certificate array. -/
def page17664 : RepresentativePage block root flagsPresent where
  representatives := Representatives17664.representativesPart
  coordinates := points17664
  checked := coordinatesOfList Representatives17664.representativesPart points17664 (by checked_rfl)
/-- The data at page 17696 of the chunked certificate array. -/
def page17696 : RepresentativePage block root flagsPresent where
  representatives := Representatives17696.representativesPart
  coordinates := points17696
  checked := coordinatesOfList Representatives17696.representativesPart points17696 (by checked_rfl)
/-- The data at page 17728 of the chunked certificate array. -/
def page17728 : RepresentativePage block root flagsPresent where
  representatives := Representatives17728.representativesPart
  coordinates := points17728
  checked := coordinatesOfList Representatives17728.representativesPart points17728 (by checked_rfl)

/-- The checked representative pages from 16384 to 17728, in row order. -/
def pagesFrom16384 : Array (RepresentativePage block root flagsPresent) :=
  #[page16384, page16416, page16448, page16480, page16512, page16544, page16576, page16608,
    page16640, page16672, page16704, page16736, page16768, page16800, page16832, page16864,
    page16896, page16928, page16960, page16992, page17024, page17056, page17088, page17120,
    page17152, page17184, page17216, page17248, page17280, page17312, page17344, page17376,
    page17408, page17440, page17472, page17504, page17536, page17568, page17600, page17632,
    page17664, page17696, page17728]

/-- The numerical coordinates from pages 16384 to 17728, in the same order. -/
def numericFrom16384 : Array (Array (ℕ × ℕ)) :=
  #[points16384, points16416, points16448, points16480, points16512, points16544, points16576,
    points16608, points16640, points16672, points16704, points16736, points16768, points16800,
    points16832, points16864, points16896, points16928, points16960, points16992, points17024,
    points17056, points17088, points17120, points17152, points17184, points17216, points17248,
    points17280, points17312, points17344, points17376, points17408, points17440, points17472,
    points17504, points17536, points17568, points17600, points17632, points17664, points17696,
    points17728]

theorem coordinatesFrom16384 :
    pagesFrom16384.map (fun page => page.coordinates) = numericFrom16384 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block328

end
