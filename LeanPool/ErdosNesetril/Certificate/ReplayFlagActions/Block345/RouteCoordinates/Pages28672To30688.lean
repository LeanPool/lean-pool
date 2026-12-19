/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates.NumericPagePartition
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0081
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0090
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 896 through 959 of block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The data at page 28672 of the chunked certificate array. -/
def page28672 : RepresentativePage block root flagsPresent where
  representatives := Representatives28672.representativesPart
  coordinates := points28672
  checked := coordinatesOfList Representatives28672.representativesPart points28672 (by checked_rfl)
/-- The data at page 28704 of the chunked certificate array. -/
def page28704 : RepresentativePage block root flagsPresent where
  representatives := Representatives28704.representativesPart
  coordinates := points28704
  checked := coordinatesOfList Representatives28704.representativesPart points28704 (by checked_rfl)
/-- The data at page 28736 of the chunked certificate array. -/
def page28736 : RepresentativePage block root flagsPresent where
  representatives := Representatives28736.representativesPart
  coordinates := points28736
  checked := coordinatesOfList Representatives28736.representativesPart points28736 (by checked_rfl)
/-- The data at page 28768 of the chunked certificate array. -/
def page28768 : RepresentativePage block root flagsPresent where
  representatives := Representatives28768.representativesPart
  coordinates := points28768
  checked := coordinatesOfList Representatives28768.representativesPart points28768 (by checked_rfl)
/-- The data at page 28800 of the chunked certificate array. -/
def page28800 : RepresentativePage block root flagsPresent where
  representatives := Representatives28800.representativesPart
  coordinates := points28800
  checked := coordinatesOfList Representatives28800.representativesPart points28800 (by checked_rfl)
/-- The data at page 28832 of the chunked certificate array. -/
def page28832 : RepresentativePage block root flagsPresent where
  representatives := Representatives28832.representativesPart
  coordinates := points28832
  checked := coordinatesOfList Representatives28832.representativesPart points28832 (by checked_rfl)
/-- The data at page 28864 of the chunked certificate array. -/
def page28864 : RepresentativePage block root flagsPresent where
  representatives := Representatives28864.representativesPart
  coordinates := points28864
  checked := coordinatesOfList Representatives28864.representativesPart points28864 (by checked_rfl)
/-- The data at page 28896 of the chunked certificate array. -/
def page28896 : RepresentativePage block root flagsPresent where
  representatives := Representatives28896.representativesPart
  coordinates := points28896
  checked := coordinatesOfList Representatives28896.representativesPart points28896 (by checked_rfl)
/-- The data at page 28928 of the chunked certificate array. -/
def page28928 : RepresentativePage block root flagsPresent where
  representatives := Representatives28928.representativesPart
  coordinates := points28928
  checked := coordinatesOfList Representatives28928.representativesPart points28928 (by checked_rfl)
/-- The data at page 28960 of the chunked certificate array. -/
def page28960 : RepresentativePage block root flagsPresent where
  representatives := Representatives28960.representativesPart
  coordinates := points28960
  checked := coordinatesOfList Representatives28960.representativesPart points28960 (by checked_rfl)
/-- The data at page 28992 of the chunked certificate array. -/
def page28992 : RepresentativePage block root flagsPresent where
  representatives := Representatives28992.representativesPart
  coordinates := points28992
  checked := coordinatesOfList Representatives28992.representativesPart points28992 (by checked_rfl)
/-- The data at page 29024 of the chunked certificate array. -/
def page29024 : RepresentativePage block root flagsPresent where
  representatives := Representatives29024.representativesPart
  coordinates := points29024
  checked := coordinatesOfList Representatives29024.representativesPart points29024 (by checked_rfl)
/-- The data at page 29056 of the chunked certificate array. -/
def page29056 : RepresentativePage block root flagsPresent where
  representatives := Representatives29056.representativesPart
  coordinates := points29056
  checked := coordinatesOfList Representatives29056.representativesPart points29056 (by checked_rfl)
/-- The data at page 29088 of the chunked certificate array. -/
def page29088 : RepresentativePage block root flagsPresent where
  representatives := Representatives29088.representativesPart
  coordinates := points29088
  checked := coordinatesOfList Representatives29088.representativesPart points29088 (by checked_rfl)
/-- The data at page 29120 of the chunked certificate array. -/
def page29120 : RepresentativePage block root flagsPresent where
  representatives := Representatives29120.representativesPart
  coordinates := points29120
  checked := coordinatesOfList Representatives29120.representativesPart points29120 (by checked_rfl)
/-- The data at page 29152 of the chunked certificate array. -/
def page29152 : RepresentativePage block root flagsPresent where
  representatives := Representatives29152.representativesPart
  coordinates := points29152
  checked := coordinatesOfList Representatives29152.representativesPart points29152 (by checked_rfl)
/-- The data at page 29184 of the chunked certificate array. -/
def page29184 : RepresentativePage block root flagsPresent where
  representatives := Representatives29184.representativesPart
  coordinates := points29184
  checked := coordinatesOfList Representatives29184.representativesPart points29184 (by checked_rfl)
/-- The data at page 29216 of the chunked certificate array. -/
def page29216 : RepresentativePage block root flagsPresent where
  representatives := Representatives29216.representativesPart
  coordinates := points29216
  checked := coordinatesOfList Representatives29216.representativesPart points29216 (by checked_rfl)
/-- The data at page 29248 of the chunked certificate array. -/
def page29248 : RepresentativePage block root flagsPresent where
  representatives := Representatives29248.representativesPart
  coordinates := points29248
  checked := coordinatesOfList Representatives29248.representativesPart points29248 (by checked_rfl)
/-- The data at page 29280 of the chunked certificate array. -/
def page29280 : RepresentativePage block root flagsPresent where
  representatives := Representatives29280.representativesPart
  coordinates := points29280
  checked := coordinatesOfList Representatives29280.representativesPart points29280 (by checked_rfl)
/-- The data at page 29312 of the chunked certificate array. -/
def page29312 : RepresentativePage block root flagsPresent where
  representatives := Representatives29312.representativesPart
  coordinates := points29312
  checked := coordinatesOfList Representatives29312.representativesPart points29312 (by checked_rfl)
/-- The data at page 29344 of the chunked certificate array. -/
def page29344 : RepresentativePage block root flagsPresent where
  representatives := Representatives29344.representativesPart
  coordinates := points29344
  checked := coordinatesOfList Representatives29344.representativesPart points29344 (by checked_rfl)
/-- The data at page 29376 of the chunked certificate array. -/
def page29376 : RepresentativePage block root flagsPresent where
  representatives := Representatives29376.representativesPart
  coordinates := points29376
  checked := coordinatesOfList Representatives29376.representativesPart points29376 (by checked_rfl)
/-- The data at page 29408 of the chunked certificate array. -/
def page29408 : RepresentativePage block root flagsPresent where
  representatives := Representatives29408.representativesPart
  coordinates := points29408
  checked := coordinatesOfList Representatives29408.representativesPart points29408 (by checked_rfl)
/-- The data at page 29440 of the chunked certificate array. -/
def page29440 : RepresentativePage block root flagsPresent where
  representatives := Representatives29440.representativesPart
  coordinates := points29440
  checked := coordinatesOfList Representatives29440.representativesPart points29440 (by checked_rfl)
/-- The data at page 29472 of the chunked certificate array. -/
def page29472 : RepresentativePage block root flagsPresent where
  representatives := Representatives29472.representativesPart
  coordinates := points29472
  checked := coordinatesOfList Representatives29472.representativesPart points29472 (by checked_rfl)
/-- The data at page 29504 of the chunked certificate array. -/
def page29504 : RepresentativePage block root flagsPresent where
  representatives := Representatives29504.representativesPart
  coordinates := points29504
  checked := coordinatesOfList Representatives29504.representativesPart points29504 (by checked_rfl)
/-- The data at page 29536 of the chunked certificate array. -/
def page29536 : RepresentativePage block root flagsPresent where
  representatives := Representatives29536.representativesPart
  coordinates := points29536
  checked := coordinatesOfList Representatives29536.representativesPart points29536 (by checked_rfl)
/-- The data at page 29568 of the chunked certificate array. -/
def page29568 : RepresentativePage block root flagsPresent where
  representatives := Representatives29568.representativesPart
  coordinates := points29568
  checked := coordinatesOfList Representatives29568.representativesPart points29568 (by checked_rfl)
/-- The data at page 29600 of the chunked certificate array. -/
def page29600 : RepresentativePage block root flagsPresent where
  representatives := Representatives29600.representativesPart
  coordinates := points29600
  checked := coordinatesOfList Representatives29600.representativesPart points29600 (by checked_rfl)
/-- The data at page 29632 of the chunked certificate array. -/
def page29632 : RepresentativePage block root flagsPresent where
  representatives := Representatives29632.representativesPart
  coordinates := points29632
  checked := coordinatesOfList Representatives29632.representativesPart points29632 (by checked_rfl)
/-- The data at page 29664 of the chunked certificate array. -/
def page29664 : RepresentativePage block root flagsPresent where
  representatives := Representatives29664.representativesPart
  coordinates := points29664
  checked := coordinatesOfList Representatives29664.representativesPart points29664 (by checked_rfl)
/-- The data at page 29696 of the chunked certificate array. -/
def page29696 : RepresentativePage block root flagsPresent where
  representatives := Representatives29696.representativesPart
  coordinates := points29696
  checked := coordinatesOfList Representatives29696.representativesPart points29696 (by checked_rfl)
/-- The data at page 29728 of the chunked certificate array. -/
def page29728 : RepresentativePage block root flagsPresent where
  representatives := Representatives29728.representativesPart
  coordinates := points29728
  checked := coordinatesOfList Representatives29728.representativesPart points29728 (by checked_rfl)
/-- The data at page 29760 of the chunked certificate array. -/
def page29760 : RepresentativePage block root flagsPresent where
  representatives := Representatives29760.representativesPart
  coordinates := points29760
  checked := coordinatesOfList Representatives29760.representativesPart points29760 (by checked_rfl)
/-- The data at page 29792 of the chunked certificate array. -/
def page29792 : RepresentativePage block root flagsPresent where
  representatives := Representatives29792.representativesPart
  coordinates := points29792
  checked := coordinatesOfList Representatives29792.representativesPart points29792 (by checked_rfl)
/-- The data at page 29824 of the chunked certificate array. -/
def page29824 : RepresentativePage block root flagsPresent where
  representatives := Representatives29824.representativesPart
  coordinates := points29824
  checked := coordinatesOfList Representatives29824.representativesPart points29824 (by checked_rfl)
/-- The data at page 29856 of the chunked certificate array. -/
def page29856 : RepresentativePage block root flagsPresent where
  representatives := Representatives29856.representativesPart
  coordinates := points29856
  checked := coordinatesOfList Representatives29856.representativesPart points29856 (by checked_rfl)
/-- The data at page 29888 of the chunked certificate array. -/
def page29888 : RepresentativePage block root flagsPresent where
  representatives := Representatives29888.representativesPart
  coordinates := points29888
  checked := coordinatesOfList Representatives29888.representativesPart points29888 (by checked_rfl)
/-- The data at page 29920 of the chunked certificate array. -/
def page29920 : RepresentativePage block root flagsPresent where
  representatives := Representatives29920.representativesPart
  coordinates := points29920
  checked := coordinatesOfList Representatives29920.representativesPart points29920 (by checked_rfl)
/-- The data at page 29952 of the chunked certificate array. -/
def page29952 : RepresentativePage block root flagsPresent where
  representatives := Representatives29952.representativesPart
  coordinates := points29952
  checked := coordinatesOfList Representatives29952.representativesPart points29952 (by checked_rfl)
/-- The data at page 29984 of the chunked certificate array. -/
def page29984 : RepresentativePage block root flagsPresent where
  representatives := Representatives29984.representativesPart
  coordinates := points29984
  checked := coordinatesOfList Representatives29984.representativesPart points29984 (by checked_rfl)
/-- The data at page 30016 of the chunked certificate array. -/
def page30016 : RepresentativePage block root flagsPresent where
  representatives := Representatives30016.representativesPart
  coordinates := points30016
  checked := coordinatesOfList Representatives30016.representativesPart points30016 (by checked_rfl)
/-- The data at page 30048 of the chunked certificate array. -/
def page30048 : RepresentativePage block root flagsPresent where
  representatives := Representatives30048.representativesPart
  coordinates := points30048
  checked := coordinatesOfList Representatives30048.representativesPart points30048 (by checked_rfl)
/-- The data at page 30080 of the chunked certificate array. -/
def page30080 : RepresentativePage block root flagsPresent where
  representatives := Representatives30080.representativesPart
  coordinates := points30080
  checked := coordinatesOfList Representatives30080.representativesPart points30080 (by checked_rfl)
/-- The data at page 30112 of the chunked certificate array. -/
def page30112 : RepresentativePage block root flagsPresent where
  representatives := Representatives30112.representativesPart
  coordinates := points30112
  checked := coordinatesOfList Representatives30112.representativesPart points30112 (by checked_rfl)
/-- The data at page 30144 of the chunked certificate array. -/
def page30144 : RepresentativePage block root flagsPresent where
  representatives := Representatives30144.representativesPart
  coordinates := points30144
  checked := coordinatesOfList Representatives30144.representativesPart points30144 (by checked_rfl)
/-- The data at page 30176 of the chunked certificate array. -/
def page30176 : RepresentativePage block root flagsPresent where
  representatives := Representatives30176.representativesPart
  coordinates := points30176
  checked := coordinatesOfList Representatives30176.representativesPart points30176 (by checked_rfl)
/-- The data at page 30208 of the chunked certificate array. -/
def page30208 : RepresentativePage block root flagsPresent where
  representatives := Representatives30208.representativesPart
  coordinates := points30208
  checked := coordinatesOfList Representatives30208.representativesPart points30208 (by checked_rfl)
/-- The data at page 30240 of the chunked certificate array. -/
def page30240 : RepresentativePage block root flagsPresent where
  representatives := Representatives30240.representativesPart
  coordinates := points30240
  checked := coordinatesOfList Representatives30240.representativesPart points30240 (by checked_rfl)
/-- The data at page 30272 of the chunked certificate array. -/
def page30272 : RepresentativePage block root flagsPresent where
  representatives := Representatives30272.representativesPart
  coordinates := points30272
  checked := coordinatesOfList Representatives30272.representativesPart points30272 (by checked_rfl)
/-- The data at page 30304 of the chunked certificate array. -/
def page30304 : RepresentativePage block root flagsPresent where
  representatives := Representatives30304.representativesPart
  coordinates := points30304
  checked := coordinatesOfList Representatives30304.representativesPart points30304 (by checked_rfl)
/-- The data at page 30336 of the chunked certificate array. -/
def page30336 : RepresentativePage block root flagsPresent where
  representatives := Representatives30336.representativesPart
  coordinates := points30336
  checked := coordinatesOfList Representatives30336.representativesPart points30336 (by checked_rfl)
/-- The data at page 30368 of the chunked certificate array. -/
def page30368 : RepresentativePage block root flagsPresent where
  representatives := Representatives30368.representativesPart
  coordinates := points30368
  checked := coordinatesOfList Representatives30368.representativesPart points30368 (by checked_rfl)
/-- The data at page 30400 of the chunked certificate array. -/
def page30400 : RepresentativePage block root flagsPresent where
  representatives := Representatives30400.representativesPart
  coordinates := points30400
  checked := coordinatesOfList Representatives30400.representativesPart points30400 (by checked_rfl)
/-- The data at page 30432 of the chunked certificate array. -/
def page30432 : RepresentativePage block root flagsPresent where
  representatives := Representatives30432.representativesPart
  coordinates := points30432
  checked := coordinatesOfList Representatives30432.representativesPart points30432 (by checked_rfl)
/-- The data at page 30464 of the chunked certificate array. -/
def page30464 : RepresentativePage block root flagsPresent where
  representatives := Representatives30464.representativesPart
  coordinates := points30464
  checked := coordinatesOfList Representatives30464.representativesPart points30464 (by checked_rfl)
/-- The data at page 30496 of the chunked certificate array. -/
def page30496 : RepresentativePage block root flagsPresent where
  representatives := Representatives30496.representativesPart
  coordinates := points30496
  checked := coordinatesOfList Representatives30496.representativesPart points30496 (by checked_rfl)
/-- The data at page 30528 of the chunked certificate array. -/
def page30528 : RepresentativePage block root flagsPresent where
  representatives := Representatives30528.representativesPart
  coordinates := points30528
  checked := coordinatesOfList Representatives30528.representativesPart points30528 (by checked_rfl)
/-- The data at page 30560 of the chunked certificate array. -/
def page30560 : RepresentativePage block root flagsPresent where
  representatives := Representatives30560.representativesPart
  coordinates := points30560
  checked := coordinatesOfList Representatives30560.representativesPart points30560 (by checked_rfl)
/-- The data at page 30592 of the chunked certificate array. -/
def page30592 : RepresentativePage block root flagsPresent where
  representatives := Representatives30592.representativesPart
  coordinates := points30592
  checked := coordinatesOfList Representatives30592.representativesPart points30592 (by checked_rfl)
/-- The data at page 30624 of the chunked certificate array. -/
def page30624 : RepresentativePage block root flagsPresent where
  representatives := Representatives30624.representativesPart
  coordinates := points30624
  checked := coordinatesOfList Representatives30624.representativesPart points30624 (by checked_rfl)
/-- The data at page 30656 of the chunked certificate array. -/
def page30656 : RepresentativePage block root flagsPresent where
  representatives := Representatives30656.representativesPart
  coordinates := points30656
  checked := coordinatesOfList Representatives30656.representativesPart points30656 (by checked_rfl)
/-- The data at page 30688 of the chunked certificate array. -/
def page30688 : RepresentativePage block root flagsPresent where
  representatives := Representatives30688.representativesPart
  coordinates := points30688
  checked := coordinatesOfList Representatives30688.representativesPart points30688 (by checked_rfl)

/-- The checked representative pages from 28672 to 30688, in row order. -/
def pagesFrom28672 : Array (RepresentativePage block root flagsPresent) :=
  #[page28672, page28704, page28736, page28768, page28800, page28832, page28864, page28896,
    page28928, page28960, page28992, page29024, page29056, page29088, page29120, page29152,
    page29184, page29216, page29248, page29280, page29312, page29344, page29376, page29408,
    page29440, page29472, page29504, page29536, page29568, page29600, page29632, page29664,
    page29696, page29728, page29760, page29792, page29824, page29856, page29888, page29920,
    page29952, page29984, page30016, page30048, page30080, page30112, page30144, page30176,
    page30208, page30240, page30272, page30304, page30336, page30368, page30400, page30432,
    page30464, page30496, page30528, page30560, page30592, page30624, page30656, page30688]

theorem coordinatesFrom28672 :
    pagesFrom28672.map (fun page => page.coordinates) = numericFrom28672 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block345

end
