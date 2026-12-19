/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates.NumericPagePartition
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0072
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0081
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 832 through 895 of block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The data at page 26624 of the chunked certificate array. -/
def page26624 : RepresentativePage block root flagsPresent where
  representatives := Representatives26624.representativesPart
  coordinates := points26624
  checked := coordinatesOfList Representatives26624.representativesPart points26624 (by checked_rfl)
/-- The data at page 26656 of the chunked certificate array. -/
def page26656 : RepresentativePage block root flagsPresent where
  representatives := Representatives26656.representativesPart
  coordinates := points26656
  checked := coordinatesOfList Representatives26656.representativesPart points26656 (by checked_rfl)
/-- The data at page 26688 of the chunked certificate array. -/
def page26688 : RepresentativePage block root flagsPresent where
  representatives := Representatives26688.representativesPart
  coordinates := points26688
  checked := coordinatesOfList Representatives26688.representativesPart points26688 (by checked_rfl)
/-- The data at page 26720 of the chunked certificate array. -/
def page26720 : RepresentativePage block root flagsPresent where
  representatives := Representatives26720.representativesPart
  coordinates := points26720
  checked := coordinatesOfList Representatives26720.representativesPart points26720 (by checked_rfl)
/-- The data at page 26752 of the chunked certificate array. -/
def page26752 : RepresentativePage block root flagsPresent where
  representatives := Representatives26752.representativesPart
  coordinates := points26752
  checked := coordinatesOfList Representatives26752.representativesPart points26752 (by checked_rfl)
/-- The data at page 26784 of the chunked certificate array. -/
def page26784 : RepresentativePage block root flagsPresent where
  representatives := Representatives26784.representativesPart
  coordinates := points26784
  checked := coordinatesOfList Representatives26784.representativesPart points26784 (by checked_rfl)
/-- The data at page 26816 of the chunked certificate array. -/
def page26816 : RepresentativePage block root flagsPresent where
  representatives := Representatives26816.representativesPart
  coordinates := points26816
  checked := coordinatesOfList Representatives26816.representativesPart points26816 (by checked_rfl)
/-- The data at page 26848 of the chunked certificate array. -/
def page26848 : RepresentativePage block root flagsPresent where
  representatives := Representatives26848.representativesPart
  coordinates := points26848
  checked := coordinatesOfList Representatives26848.representativesPart points26848 (by checked_rfl)
/-- The data at page 26880 of the chunked certificate array. -/
def page26880 : RepresentativePage block root flagsPresent where
  representatives := Representatives26880.representativesPart
  coordinates := points26880
  checked := coordinatesOfList Representatives26880.representativesPart points26880 (by checked_rfl)
/-- The data at page 26912 of the chunked certificate array. -/
def page26912 : RepresentativePage block root flagsPresent where
  representatives := Representatives26912.representativesPart
  coordinates := points26912
  checked := coordinatesOfList Representatives26912.representativesPart points26912 (by checked_rfl)
/-- The data at page 26944 of the chunked certificate array. -/
def page26944 : RepresentativePage block root flagsPresent where
  representatives := Representatives26944.representativesPart
  coordinates := points26944
  checked := coordinatesOfList Representatives26944.representativesPart points26944 (by checked_rfl)
/-- The data at page 26976 of the chunked certificate array. -/
def page26976 : RepresentativePage block root flagsPresent where
  representatives := Representatives26976.representativesPart
  coordinates := points26976
  checked := coordinatesOfList Representatives26976.representativesPart points26976 (by checked_rfl)
/-- The data at page 27008 of the chunked certificate array. -/
def page27008 : RepresentativePage block root flagsPresent where
  representatives := Representatives27008.representativesPart
  coordinates := points27008
  checked := coordinatesOfList Representatives27008.representativesPart points27008 (by checked_rfl)
/-- The data at page 27040 of the chunked certificate array. -/
def page27040 : RepresentativePage block root flagsPresent where
  representatives := Representatives27040.representativesPart
  coordinates := points27040
  checked := coordinatesOfList Representatives27040.representativesPart points27040 (by checked_rfl)
/-- The data at page 27072 of the chunked certificate array. -/
def page27072 : RepresentativePage block root flagsPresent where
  representatives := Representatives27072.representativesPart
  coordinates := points27072
  checked := coordinatesOfList Representatives27072.representativesPart points27072 (by checked_rfl)
/-- The data at page 27104 of the chunked certificate array. -/
def page27104 : RepresentativePage block root flagsPresent where
  representatives := Representatives27104.representativesPart
  coordinates := points27104
  checked := coordinatesOfList Representatives27104.representativesPart points27104 (by checked_rfl)
/-- The data at page 27136 of the chunked certificate array. -/
def page27136 : RepresentativePage block root flagsPresent where
  representatives := Representatives27136.representativesPart
  coordinates := points27136
  checked := coordinatesOfList Representatives27136.representativesPart points27136 (by checked_rfl)
/-- The data at page 27168 of the chunked certificate array. -/
def page27168 : RepresentativePage block root flagsPresent where
  representatives := Representatives27168.representativesPart
  coordinates := points27168
  checked := coordinatesOfList Representatives27168.representativesPart points27168 (by checked_rfl)
/-- The data at page 27200 of the chunked certificate array. -/
def page27200 : RepresentativePage block root flagsPresent where
  representatives := Representatives27200.representativesPart
  coordinates := points27200
  checked := coordinatesOfList Representatives27200.representativesPart points27200 (by checked_rfl)
/-- The data at page 27232 of the chunked certificate array. -/
def page27232 : RepresentativePage block root flagsPresent where
  representatives := Representatives27232.representativesPart
  coordinates := points27232
  checked := coordinatesOfList Representatives27232.representativesPart points27232 (by checked_rfl)
/-- The data at page 27264 of the chunked certificate array. -/
def page27264 : RepresentativePage block root flagsPresent where
  representatives := Representatives27264.representativesPart
  coordinates := points27264
  checked := coordinatesOfList Representatives27264.representativesPart points27264 (by checked_rfl)
/-- The data at page 27296 of the chunked certificate array. -/
def page27296 : RepresentativePage block root flagsPresent where
  representatives := Representatives27296.representativesPart
  coordinates := points27296
  checked := coordinatesOfList Representatives27296.representativesPart points27296 (by checked_rfl)
/-- The data at page 27328 of the chunked certificate array. -/
def page27328 : RepresentativePage block root flagsPresent where
  representatives := Representatives27328.representativesPart
  coordinates := points27328
  checked := coordinatesOfList Representatives27328.representativesPart points27328 (by checked_rfl)
/-- The data at page 27360 of the chunked certificate array. -/
def page27360 : RepresentativePage block root flagsPresent where
  representatives := Representatives27360.representativesPart
  coordinates := points27360
  checked := coordinatesOfList Representatives27360.representativesPart points27360 (by checked_rfl)
/-- The data at page 27392 of the chunked certificate array. -/
def page27392 : RepresentativePage block root flagsPresent where
  representatives := Representatives27392.representativesPart
  coordinates := points27392
  checked := coordinatesOfList Representatives27392.representativesPart points27392 (by checked_rfl)
/-- The data at page 27424 of the chunked certificate array. -/
def page27424 : RepresentativePage block root flagsPresent where
  representatives := Representatives27424.representativesPart
  coordinates := points27424
  checked := coordinatesOfList Representatives27424.representativesPart points27424 (by checked_rfl)
/-- The data at page 27456 of the chunked certificate array. -/
def page27456 : RepresentativePage block root flagsPresent where
  representatives := Representatives27456.representativesPart
  coordinates := points27456
  checked := coordinatesOfList Representatives27456.representativesPart points27456 (by checked_rfl)
/-- The data at page 27488 of the chunked certificate array. -/
def page27488 : RepresentativePage block root flagsPresent where
  representatives := Representatives27488.representativesPart
  coordinates := points27488
  checked := coordinatesOfList Representatives27488.representativesPart points27488 (by checked_rfl)
/-- The data at page 27520 of the chunked certificate array. -/
def page27520 : RepresentativePage block root flagsPresent where
  representatives := Representatives27520.representativesPart
  coordinates := points27520
  checked := coordinatesOfList Representatives27520.representativesPart points27520 (by checked_rfl)
/-- The data at page 27552 of the chunked certificate array. -/
def page27552 : RepresentativePage block root flagsPresent where
  representatives := Representatives27552.representativesPart
  coordinates := points27552
  checked := coordinatesOfList Representatives27552.representativesPart points27552 (by checked_rfl)
/-- The data at page 27584 of the chunked certificate array. -/
def page27584 : RepresentativePage block root flagsPresent where
  representatives := Representatives27584.representativesPart
  coordinates := points27584
  checked := coordinatesOfList Representatives27584.representativesPart points27584 (by checked_rfl)
/-- The data at page 27616 of the chunked certificate array. -/
def page27616 : RepresentativePage block root flagsPresent where
  representatives := Representatives27616.representativesPart
  coordinates := points27616
  checked := coordinatesOfList Representatives27616.representativesPart points27616 (by checked_rfl)
/-- The data at page 27648 of the chunked certificate array. -/
def page27648 : RepresentativePage block root flagsPresent where
  representatives := Representatives27648.representativesPart
  coordinates := points27648
  checked := coordinatesOfList Representatives27648.representativesPart points27648 (by checked_rfl)
/-- The data at page 27680 of the chunked certificate array. -/
def page27680 : RepresentativePage block root flagsPresent where
  representatives := Representatives27680.representativesPart
  coordinates := points27680
  checked := coordinatesOfList Representatives27680.representativesPart points27680 (by checked_rfl)
/-- The data at page 27712 of the chunked certificate array. -/
def page27712 : RepresentativePage block root flagsPresent where
  representatives := Representatives27712.representativesPart
  coordinates := points27712
  checked := coordinatesOfList Representatives27712.representativesPart points27712 (by checked_rfl)
/-- The data at page 27744 of the chunked certificate array. -/
def page27744 : RepresentativePage block root flagsPresent where
  representatives := Representatives27744.representativesPart
  coordinates := points27744
  checked := coordinatesOfList Representatives27744.representativesPart points27744 (by checked_rfl)
/-- The data at page 27776 of the chunked certificate array. -/
def page27776 : RepresentativePage block root flagsPresent where
  representatives := Representatives27776.representativesPart
  coordinates := points27776
  checked := coordinatesOfList Representatives27776.representativesPart points27776 (by checked_rfl)
/-- The data at page 27808 of the chunked certificate array. -/
def page27808 : RepresentativePage block root flagsPresent where
  representatives := Representatives27808.representativesPart
  coordinates := points27808
  checked := coordinatesOfList Representatives27808.representativesPart points27808 (by checked_rfl)
/-- The data at page 27840 of the chunked certificate array. -/
def page27840 : RepresentativePage block root flagsPresent where
  representatives := Representatives27840.representativesPart
  coordinates := points27840
  checked := coordinatesOfList Representatives27840.representativesPart points27840 (by checked_rfl)
/-- The data at page 27872 of the chunked certificate array. -/
def page27872 : RepresentativePage block root flagsPresent where
  representatives := Representatives27872.representativesPart
  coordinates := points27872
  checked := coordinatesOfList Representatives27872.representativesPart points27872 (by checked_rfl)
/-- The data at page 27904 of the chunked certificate array. -/
def page27904 : RepresentativePage block root flagsPresent where
  representatives := Representatives27904.representativesPart
  coordinates := points27904
  checked := coordinatesOfList Representatives27904.representativesPart points27904 (by checked_rfl)
/-- The data at page 27936 of the chunked certificate array. -/
def page27936 : RepresentativePage block root flagsPresent where
  representatives := Representatives27936.representativesPart
  coordinates := points27936
  checked := coordinatesOfList Representatives27936.representativesPart points27936 (by checked_rfl)
/-- The data at page 27968 of the chunked certificate array. -/
def page27968 : RepresentativePage block root flagsPresent where
  representatives := Representatives27968.representativesPart
  coordinates := points27968
  checked := coordinatesOfList Representatives27968.representativesPart points27968 (by checked_rfl)
/-- The data at page 28000 of the chunked certificate array. -/
def page28000 : RepresentativePage block root flagsPresent where
  representatives := Representatives28000.representativesPart
  coordinates := points28000
  checked := coordinatesOfList Representatives28000.representativesPart points28000 (by checked_rfl)
/-- The data at page 28032 of the chunked certificate array. -/
def page28032 : RepresentativePage block root flagsPresent where
  representatives := Representatives28032.representativesPart
  coordinates := points28032
  checked := coordinatesOfList Representatives28032.representativesPart points28032 (by checked_rfl)
/-- The data at page 28064 of the chunked certificate array. -/
def page28064 : RepresentativePage block root flagsPresent where
  representatives := Representatives28064.representativesPart
  coordinates := points28064
  checked := coordinatesOfList Representatives28064.representativesPart points28064 (by checked_rfl)
/-- The data at page 28096 of the chunked certificate array. -/
def page28096 : RepresentativePage block root flagsPresent where
  representatives := Representatives28096.representativesPart
  coordinates := points28096
  checked := coordinatesOfList Representatives28096.representativesPart points28096 (by checked_rfl)
/-- The data at page 28128 of the chunked certificate array. -/
def page28128 : RepresentativePage block root flagsPresent where
  representatives := Representatives28128.representativesPart
  coordinates := points28128
  checked := coordinatesOfList Representatives28128.representativesPart points28128 (by checked_rfl)
/-- The data at page 28160 of the chunked certificate array. -/
def page28160 : RepresentativePage block root flagsPresent where
  representatives := Representatives28160.representativesPart
  coordinates := points28160
  checked := coordinatesOfList Representatives28160.representativesPart points28160 (by checked_rfl)
/-- The data at page 28192 of the chunked certificate array. -/
def page28192 : RepresentativePage block root flagsPresent where
  representatives := Representatives28192.representativesPart
  coordinates := points28192
  checked := coordinatesOfList Representatives28192.representativesPart points28192 (by checked_rfl)
/-- The data at page 28224 of the chunked certificate array. -/
def page28224 : RepresentativePage block root flagsPresent where
  representatives := Representatives28224.representativesPart
  coordinates := points28224
  checked := coordinatesOfList Representatives28224.representativesPart points28224 (by checked_rfl)
/-- The data at page 28256 of the chunked certificate array. -/
def page28256 : RepresentativePage block root flagsPresent where
  representatives := Representatives28256.representativesPart
  coordinates := points28256
  checked := coordinatesOfList Representatives28256.representativesPart points28256 (by checked_rfl)
/-- The data at page 28288 of the chunked certificate array. -/
def page28288 : RepresentativePage block root flagsPresent where
  representatives := Representatives28288.representativesPart
  coordinates := points28288
  checked := coordinatesOfList Representatives28288.representativesPart points28288 (by checked_rfl)
/-- The data at page 28320 of the chunked certificate array. -/
def page28320 : RepresentativePage block root flagsPresent where
  representatives := Representatives28320.representativesPart
  coordinates := points28320
  checked := coordinatesOfList Representatives28320.representativesPart points28320 (by checked_rfl)
/-- The data at page 28352 of the chunked certificate array. -/
def page28352 : RepresentativePage block root flagsPresent where
  representatives := Representatives28352.representativesPart
  coordinates := points28352
  checked := coordinatesOfList Representatives28352.representativesPart points28352 (by checked_rfl)
/-- The data at page 28384 of the chunked certificate array. -/
def page28384 : RepresentativePage block root flagsPresent where
  representatives := Representatives28384.representativesPart
  coordinates := points28384
  checked := coordinatesOfList Representatives28384.representativesPart points28384 (by checked_rfl)
/-- The data at page 28416 of the chunked certificate array. -/
def page28416 : RepresentativePage block root flagsPresent where
  representatives := Representatives28416.representativesPart
  coordinates := points28416
  checked := coordinatesOfList Representatives28416.representativesPart points28416 (by checked_rfl)
/-- The data at page 28448 of the chunked certificate array. -/
def page28448 : RepresentativePage block root flagsPresent where
  representatives := Representatives28448.representativesPart
  coordinates := points28448
  checked := coordinatesOfList Representatives28448.representativesPart points28448 (by checked_rfl)
/-- The data at page 28480 of the chunked certificate array. -/
def page28480 : RepresentativePage block root flagsPresent where
  representatives := Representatives28480.representativesPart
  coordinates := points28480
  checked := coordinatesOfList Representatives28480.representativesPart points28480 (by checked_rfl)
/-- The data at page 28512 of the chunked certificate array. -/
def page28512 : RepresentativePage block root flagsPresent where
  representatives := Representatives28512.representativesPart
  coordinates := points28512
  checked := coordinatesOfList Representatives28512.representativesPart points28512 (by checked_rfl)
/-- The data at page 28544 of the chunked certificate array. -/
def page28544 : RepresentativePage block root flagsPresent where
  representatives := Representatives28544.representativesPart
  coordinates := points28544
  checked := coordinatesOfList Representatives28544.representativesPart points28544 (by checked_rfl)
/-- The data at page 28576 of the chunked certificate array. -/
def page28576 : RepresentativePage block root flagsPresent where
  representatives := Representatives28576.representativesPart
  coordinates := points28576
  checked := coordinatesOfList Representatives28576.representativesPart points28576 (by checked_rfl)
/-- The data at page 28608 of the chunked certificate array. -/
def page28608 : RepresentativePage block root flagsPresent where
  representatives := Representatives28608.representativesPart
  coordinates := points28608
  checked := coordinatesOfList Representatives28608.representativesPart points28608 (by checked_rfl)
/-- The data at page 28640 of the chunked certificate array. -/
def page28640 : RepresentativePage block root flagsPresent where
  representatives := Representatives28640.representativesPart
  coordinates := points28640
  checked := coordinatesOfList Representatives28640.representativesPart points28640 (by checked_rfl)

/-- The checked representative pages from 26624 to 28640, in row order. -/
def pagesFrom26624 : Array (RepresentativePage block root flagsPresent) :=
  #[page26624, page26656, page26688, page26720, page26752, page26784, page26816, page26848,
    page26880, page26912, page26944, page26976, page27008, page27040, page27072, page27104,
    page27136, page27168, page27200, page27232, page27264, page27296, page27328, page27360,
    page27392, page27424, page27456, page27488, page27520, page27552, page27584, page27616,
    page27648, page27680, page27712, page27744, page27776, page27808, page27840, page27872,
    page27904, page27936, page27968, page28000, page28032, page28064, page28096, page28128,
    page28160, page28192, page28224, page28256, page28288, page28320, page28352, page28384,
    page28416, page28448, page28480, page28512, page28544, page28576, page28608, page28640]

theorem coordinatesFrom26624 :
    pagesFrom26624.map (fun page => page.coordinates) = numericFrom26624 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block345

end
