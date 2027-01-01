/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.FirstHalf
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block337.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates.Pages00000To02016
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates.Pages02048To04064
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates.Pages04096To06112
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates.Pages06144To08160
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates.Pages08192To10208
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates.Pages10240To12256
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates.Pages12288To14304
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates.Pages14336To16352
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates.Pages16384To18400
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates.Pages18432To19328
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Assemble the checked coordinate pages for block 337. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block337

open EN.Certificate.ReplayGluingRows.Block337 VerifiedFlagAction

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[pagesFrom0000, pagesFrom2048, pagesFrom4096, pagesFrom6144, pagesFrom8192,
    pagesFrom10240, pagesFrom12288, pagesFrom14336, pagesFrom16384, pagesFrom18432].flatten

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := by
  checked_rfl


private theorem numericPage_partition :
    #[numericFrom0000, numericFrom2048, numericFrom4096,
      numericFrom6144, numericFrom8192, numericFrom10240,
      numericFrom12288, numericFrom14336, numericFrom16384,
      numericFrom18432].flatten = numericPages := by
  checked_rfl

theorem numericPages_eq : numericPages = representativePages.map (fun page => page.coordinates)
    := by
  symm
  rw [representativePages, Array.map_flatten]
  simp only [List.map_toArray, List.map_cons, List.map_nil,
    coordinatesFrom0000, coordinatesFrom2048, coordinatesFrom4096, coordinatesFrom6144,
    coordinatesFrom8192, coordinatesFrom10240, coordinatesFrom12288, coordinatesFrom14336,
    coordinatesFrom16384, coordinatesFrom18432]
  exact numericPage_partition

end EN.Certificate.ReplayFlagActions.Block337

end
