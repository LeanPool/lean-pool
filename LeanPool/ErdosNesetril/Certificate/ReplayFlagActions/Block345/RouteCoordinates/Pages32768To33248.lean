/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates.NumericPagePartition
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0099
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 1024 through 1039 of block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The data at page 32768 of the chunked certificate array. -/
def page32768 : RepresentativePage block root flagsPresent where
  representatives := Representatives32768.representativesPart
  coordinates := points32768
  checked := coordinatesOfList Representatives32768.representativesPart points32768 (by checked_rfl)
/-- The data at page 32800 of the chunked certificate array. -/
def page32800 : RepresentativePage block root flagsPresent where
  representatives := Representatives32800.representativesPart
  coordinates := points32800
  checked := coordinatesOfList Representatives32800.representativesPart points32800 (by checked_rfl)
/-- The data at page 32832 of the chunked certificate array. -/
def page32832 : RepresentativePage block root flagsPresent where
  representatives := Representatives32832.representativesPart
  coordinates := points32832
  checked := coordinatesOfList Representatives32832.representativesPart points32832 (by checked_rfl)
/-- The data at page 32864 of the chunked certificate array. -/
def page32864 : RepresentativePage block root flagsPresent where
  representatives := Representatives32864.representativesPart
  coordinates := points32864
  checked := coordinatesOfList Representatives32864.representativesPart points32864 (by checked_rfl)
/-- The data at page 32896 of the chunked certificate array. -/
def page32896 : RepresentativePage block root flagsPresent where
  representatives := Representatives32896.representativesPart
  coordinates := points32896
  checked := coordinatesOfList Representatives32896.representativesPart points32896 (by checked_rfl)
/-- The data at page 32928 of the chunked certificate array. -/
def page32928 : RepresentativePage block root flagsPresent where
  representatives := Representatives32928.representativesPart
  coordinates := points32928
  checked := coordinatesOfList Representatives32928.representativesPart points32928 (by checked_rfl)
/-- The data at page 32960 of the chunked certificate array. -/
def page32960 : RepresentativePage block root flagsPresent where
  representatives := Representatives32960.representativesPart
  coordinates := points32960
  checked := coordinatesOfList Representatives32960.representativesPart points32960 (by checked_rfl)
/-- The data at page 32992 of the chunked certificate array. -/
def page32992 : RepresentativePage block root flagsPresent where
  representatives := Representatives32992.representativesPart
  coordinates := points32992
  checked := coordinatesOfList Representatives32992.representativesPart points32992 (by checked_rfl)
/-- The data at page 33024 of the chunked certificate array. -/
def page33024 : RepresentativePage block root flagsPresent where
  representatives := Representatives33024.representativesPart
  coordinates := points33024
  checked := coordinatesOfList Representatives33024.representativesPart points33024 (by checked_rfl)
/-- The data at page 33056 of the chunked certificate array. -/
def page33056 : RepresentativePage block root flagsPresent where
  representatives := Representatives33056.representativesPart
  coordinates := points33056
  checked := coordinatesOfList Representatives33056.representativesPart points33056 (by checked_rfl)
/-- The data at page 33088 of the chunked certificate array. -/
def page33088 : RepresentativePage block root flagsPresent where
  representatives := Representatives33088.representativesPart
  coordinates := points33088
  checked := coordinatesOfList Representatives33088.representativesPart points33088 (by checked_rfl)
/-- The data at page 33120 of the chunked certificate array. -/
def page33120 : RepresentativePage block root flagsPresent where
  representatives := Representatives33120.representativesPart
  coordinates := points33120
  checked := coordinatesOfList Representatives33120.representativesPart points33120 (by checked_rfl)
/-- The data at page 33152 of the chunked certificate array. -/
def page33152 : RepresentativePage block root flagsPresent where
  representatives := Representatives33152.representativesPart
  coordinates := points33152
  checked := coordinatesOfList Representatives33152.representativesPart points33152 (by checked_rfl)
/-- The data at page 33184 of the chunked certificate array. -/
def page33184 : RepresentativePage block root flagsPresent where
  representatives := Representatives33184.representativesPart
  coordinates := points33184
  checked := coordinatesOfList Representatives33184.representativesPart points33184 (by checked_rfl)
/-- The data at page 33216 of the chunked certificate array. -/
def page33216 : RepresentativePage block root flagsPresent where
  representatives := Representatives33216.representativesPart
  coordinates := points33216
  checked := coordinatesOfList Representatives33216.representativesPart points33216 (by checked_rfl)
/-- The data at page 33248 of the chunked certificate array. -/
def page33248 : RepresentativePage block root flagsPresent where
  representatives := Representatives33248.representativesPart
  coordinates := points33248
  checked := coordinatesOfList Representatives33248.representativesPart points33248 (by checked_rfl)

/-- The checked representative pages from 32768 to 33248, in row order. -/
def pagesFrom32768 : Array (RepresentativePage block root flagsPresent) :=
  #[page32768, page32800, page32832, page32864, page32896, page32928, page32960, page32992,
    page33024, page33056, page33088, page33120, page33152, page33184, page33216, page33248]

theorem coordinatesFrom32768 :
    pagesFrom32768.map (fun page => page.coordinates) = numericFrom32768 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block345

end
