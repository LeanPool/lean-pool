/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block346.PageCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock346.B0021
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock346.B0025
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 448 through 487 of block 346. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block346

open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The data at page 14336 of the chunked certificate array. -/
def page14336 : RepresentativePage block root flagsPresent where
  representatives := Representatives14336.representativesPart
  coordinates := points14336
  checked := coordinatesOfList Representatives14336.representativesPart points14336 (by checked_rfl)
/-- The data at page 14368 of the chunked certificate array. -/
def page14368 : RepresentativePage block root flagsPresent where
  representatives := Representatives14368.representativesPart
  coordinates := points14368
  checked := coordinatesOfList Representatives14368.representativesPart points14368 (by checked_rfl)
/-- The data at page 14400 of the chunked certificate array. -/
def page14400 : RepresentativePage block root flagsPresent where
  representatives := Representatives14400.representativesPart
  coordinates := points14400
  checked := coordinatesOfList Representatives14400.representativesPart points14400 (by checked_rfl)
/-- The data at page 14432 of the chunked certificate array. -/
def page14432 : RepresentativePage block root flagsPresent where
  representatives := Representatives14432.representativesPart
  coordinates := points14432
  checked := coordinatesOfList Representatives14432.representativesPart points14432 (by checked_rfl)
/-- The data at page 14464 of the chunked certificate array. -/
def page14464 : RepresentativePage block root flagsPresent where
  representatives := Representatives14464.representativesPart
  coordinates := points14464
  checked := coordinatesOfList Representatives14464.representativesPart points14464 (by checked_rfl)
/-- The data at page 14496 of the chunked certificate array. -/
def page14496 : RepresentativePage block root flagsPresent where
  representatives := Representatives14496.representativesPart
  coordinates := points14496
  checked := coordinatesOfList Representatives14496.representativesPart points14496 (by checked_rfl)
/-- The data at page 14528 of the chunked certificate array. -/
def page14528 : RepresentativePage block root flagsPresent where
  representatives := Representatives14528.representativesPart
  coordinates := points14528
  checked := coordinatesOfList Representatives14528.representativesPart points14528 (by checked_rfl)
/-- The data at page 14560 of the chunked certificate array. -/
def page14560 : RepresentativePage block root flagsPresent where
  representatives := Representatives14560.representativesPart
  coordinates := points14560
  checked := coordinatesOfList Representatives14560.representativesPart points14560 (by checked_rfl)
/-- The data at page 14592 of the chunked certificate array. -/
def page14592 : RepresentativePage block root flagsPresent where
  representatives := Representatives14592.representativesPart
  coordinates := points14592
  checked := coordinatesOfList Representatives14592.representativesPart points14592 (by checked_rfl)
/-- The data at page 14624 of the chunked certificate array. -/
def page14624 : RepresentativePage block root flagsPresent where
  representatives := Representatives14624.representativesPart
  coordinates := points14624
  checked := coordinatesOfList Representatives14624.representativesPart points14624 (by checked_rfl)
/-- The data at page 14656 of the chunked certificate array. -/
def page14656 : RepresentativePage block root flagsPresent where
  representatives := Representatives14656.representativesPart
  coordinates := points14656
  checked := coordinatesOfList Representatives14656.representativesPart points14656 (by checked_rfl)
/-- The data at page 14688 of the chunked certificate array. -/
def page14688 : RepresentativePage block root flagsPresent where
  representatives := Representatives14688.representativesPart
  coordinates := points14688
  checked := coordinatesOfList Representatives14688.representativesPart points14688 (by checked_rfl)
/-- The data at page 14720 of the chunked certificate array. -/
def page14720 : RepresentativePage block root flagsPresent where
  representatives := Representatives14720.representativesPart
  coordinates := points14720
  checked := coordinatesOfList Representatives14720.representativesPart points14720 (by checked_rfl)
/-- The data at page 14752 of the chunked certificate array. -/
def page14752 : RepresentativePage block root flagsPresent where
  representatives := Representatives14752.representativesPart
  coordinates := points14752
  checked := coordinatesOfList Representatives14752.representativesPart points14752 (by checked_rfl)
/-- The data at page 14784 of the chunked certificate array. -/
def page14784 : RepresentativePage block root flagsPresent where
  representatives := Representatives14784.representativesPart
  coordinates := points14784
  checked := coordinatesOfList Representatives14784.representativesPart points14784 (by checked_rfl)
/-- The data at page 14816 of the chunked certificate array. -/
def page14816 : RepresentativePage block root flagsPresent where
  representatives := Representatives14816.representativesPart
  coordinates := points14816
  checked := coordinatesOfList Representatives14816.representativesPart points14816 (by checked_rfl)
/-- The data at page 14848 of the chunked certificate array. -/
def page14848 : RepresentativePage block root flagsPresent where
  representatives := Representatives14848.representativesPart
  coordinates := points14848
  checked := coordinatesOfList Representatives14848.representativesPart points14848 (by checked_rfl)
/-- The data at page 14880 of the chunked certificate array. -/
def page14880 : RepresentativePage block root flagsPresent where
  representatives := Representatives14880.representativesPart
  coordinates := points14880
  checked := coordinatesOfList Representatives14880.representativesPart points14880 (by checked_rfl)
/-- The data at page 14912 of the chunked certificate array. -/
def page14912 : RepresentativePage block root flagsPresent where
  representatives := Representatives14912.representativesPart
  coordinates := points14912
  checked := coordinatesOfList Representatives14912.representativesPart points14912 (by checked_rfl)
/-- The data at page 14944 of the chunked certificate array. -/
def page14944 : RepresentativePage block root flagsPresent where
  representatives := Representatives14944.representativesPart
  coordinates := points14944
  checked := coordinatesOfList Representatives14944.representativesPart points14944 (by checked_rfl)
/-- The data at page 14976 of the chunked certificate array. -/
def page14976 : RepresentativePage block root flagsPresent where
  representatives := Representatives14976.representativesPart
  coordinates := points14976
  checked := coordinatesOfList Representatives14976.representativesPart points14976 (by checked_rfl)
/-- The data at page 15008 of the chunked certificate array. -/
def page15008 : RepresentativePage block root flagsPresent where
  representatives := Representatives15008.representativesPart
  coordinates := points15008
  checked := coordinatesOfList Representatives15008.representativesPart points15008 (by checked_rfl)
/-- The data at page 15040 of the chunked certificate array. -/
def page15040 : RepresentativePage block root flagsPresent where
  representatives := Representatives15040.representativesPart
  coordinates := points15040
  checked := coordinatesOfList Representatives15040.representativesPart points15040 (by checked_rfl)
/-- The data at page 15072 of the chunked certificate array. -/
def page15072 : RepresentativePage block root flagsPresent where
  representatives := Representatives15072.representativesPart
  coordinates := points15072
  checked := coordinatesOfList Representatives15072.representativesPart points15072 (by checked_rfl)
/-- The data at page 15104 of the chunked certificate array. -/
def page15104 : RepresentativePage block root flagsPresent where
  representatives := Representatives15104.representativesPart
  coordinates := points15104
  checked := coordinatesOfList Representatives15104.representativesPart points15104 (by checked_rfl)
/-- The data at page 15136 of the chunked certificate array. -/
def page15136 : RepresentativePage block root flagsPresent where
  representatives := Representatives15136.representativesPart
  coordinates := points15136
  checked := coordinatesOfList Representatives15136.representativesPart points15136 (by checked_rfl)
/-- The data at page 15168 of the chunked certificate array. -/
def page15168 : RepresentativePage block root flagsPresent where
  representatives := Representatives15168.representativesPart
  coordinates := points15168
  checked := coordinatesOfList Representatives15168.representativesPart points15168 (by checked_rfl)
/-- The data at page 15200 of the chunked certificate array. -/
def page15200 : RepresentativePage block root flagsPresent where
  representatives := Representatives15200.representativesPart
  coordinates := points15200
  checked := coordinatesOfList Representatives15200.representativesPart points15200 (by checked_rfl)
/-- The data at page 15232 of the chunked certificate array. -/
def page15232 : RepresentativePage block root flagsPresent where
  representatives := Representatives15232.representativesPart
  coordinates := points15232
  checked := coordinatesOfList Representatives15232.representativesPart points15232 (by checked_rfl)
/-- The data at page 15264 of the chunked certificate array. -/
def page15264 : RepresentativePage block root flagsPresent where
  representatives := Representatives15264.representativesPart
  coordinates := points15264
  checked := coordinatesOfList Representatives15264.representativesPart points15264 (by checked_rfl)
/-- The data at page 15296 of the chunked certificate array. -/
def page15296 : RepresentativePage block root flagsPresent where
  representatives := Representatives15296.representativesPart
  coordinates := points15296
  checked := coordinatesOfList Representatives15296.representativesPart points15296 (by checked_rfl)
/-- The data at page 15328 of the chunked certificate array. -/
def page15328 : RepresentativePage block root flagsPresent where
  representatives := Representatives15328.representativesPart
  coordinates := points15328
  checked := coordinatesOfList Representatives15328.representativesPart points15328 (by checked_rfl)
/-- The data at page 15360 of the chunked certificate array. -/
def page15360 : RepresentativePage block root flagsPresent where
  representatives := Representatives15360.representativesPart
  coordinates := points15360
  checked := coordinatesOfList Representatives15360.representativesPart points15360 (by checked_rfl)
/-- The data at page 15392 of the chunked certificate array. -/
def page15392 : RepresentativePage block root flagsPresent where
  representatives := Representatives15392.representativesPart
  coordinates := points15392
  checked := coordinatesOfList Representatives15392.representativesPart points15392 (by checked_rfl)
/-- The data at page 15424 of the chunked certificate array. -/
def page15424 : RepresentativePage block root flagsPresent where
  representatives := Representatives15424.representativesPart
  coordinates := points15424
  checked := coordinatesOfList Representatives15424.representativesPart points15424 (by checked_rfl)
/-- The data at page 15456 of the chunked certificate array. -/
def page15456 : RepresentativePage block root flagsPresent where
  representatives := Representatives15456.representativesPart
  coordinates := points15456
  checked := coordinatesOfList Representatives15456.representativesPart points15456 (by checked_rfl)
/-- The data at page 15488 of the chunked certificate array. -/
def page15488 : RepresentativePage block root flagsPresent where
  representatives := Representatives15488.representativesPart
  coordinates := points15488
  checked := coordinatesOfList Representatives15488.representativesPart points15488 (by checked_rfl)
/-- The data at page 15520 of the chunked certificate array. -/
def page15520 : RepresentativePage block root flagsPresent where
  representatives := Representatives15520.representativesPart
  coordinates := points15520
  checked := coordinatesOfList Representatives15520.representativesPart points15520 (by checked_rfl)
/-- The data at page 15552 of the chunked certificate array. -/
def page15552 : RepresentativePage block root flagsPresent where
  representatives := Representatives15552.representativesPart
  coordinates := points15552
  checked := coordinatesOfList Representatives15552.representativesPart points15552 (by checked_rfl)
/-- The data at page 15584 of the chunked certificate array. -/
def page15584 : RepresentativePage block root flagsPresent where
  representatives := Representatives15584.representativesPart
  coordinates := points15584
  checked := coordinatesOfList Representatives15584.representativesPart points15584 (by checked_rfl)

/-- The checked representative pages from 14336 to 15584, in row order. -/
def pagesFrom14336 : Array (RepresentativePage block root flagsPresent) :=
  #[page14336, page14368, page14400, page14432, page14464, page14496, page14528, page14560,
    page14592, page14624, page14656, page14688, page14720, page14752, page14784, page14816,
    page14848, page14880, page14912, page14944, page14976, page15008, page15040, page15072,
    page15104, page15136, page15168, page15200, page15232, page15264, page15296, page15328,
    page15360, page15392, page15424, page15456, page15488, page15520, page15552, page15584]

/-- The numerical coordinates from pages 14336 to 15584, in the same order. -/
def numericFrom14336 : Array (Array (ℕ × ℕ)) :=
  #[points14336, points14368, points14400, points14432, points14464, points14496, points14528,
    points14560, points14592, points14624, points14656, points14688, points14720, points14752,
    points14784, points14816, points14848, points14880, points14912, points14944, points14976,
    points15008, points15040, points15072, points15104, points15136, points15168, points15200,
    points15232, points15264, points15296, points15328, points15360, points15392, points15424,
    points15456, points15488, points15520, points15552, points15584]

theorem coordinatesFrom14336 :
    pagesFrom14336.map (fun page => page.coordinates) = numericFrom14336 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block346

end
