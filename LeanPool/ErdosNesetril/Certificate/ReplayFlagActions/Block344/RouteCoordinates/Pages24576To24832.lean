/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock344.B0063
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 768 through 776 of block 344. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block344

open EN.Certificate.ReplayGluingRows.Block344 VerifiedFlagAction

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

/-- The checked representative pages from 24576 to 24832, in row order. -/
def pagesFrom24576 : Array (RepresentativePage block root flagsPresent) :=
  #[page24576, page24608, page24640, page24672, page24704, page24736, page24768, page24800,
    page24832]

/-- The numerical coordinates from pages 24576 to 24832, in the same order. -/
def numericFrom24576 : Array (Array (ℕ × ℕ)) :=
  #[points24576, points24608, points24640, points24672, points24704, points24736, points24768,
    points24800, points24832]

theorem coordinatesFrom24576 :
    pagesFrom24576.map (fun page => page.coordinates) = numericFrom24576 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block344

end
