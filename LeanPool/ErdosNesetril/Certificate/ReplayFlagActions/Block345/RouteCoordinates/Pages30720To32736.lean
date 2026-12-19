/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates.NumericPagePartition
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0090
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0099
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 960 through 1023 of block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The data at page 30720 of the chunked certificate array. -/
def page30720 : RepresentativePage block root flagsPresent where
  representatives := Representatives30720.representativesPart
  coordinates := points30720
  checked := coordinatesOfList Representatives30720.representativesPart points30720 (by checked_rfl)
/-- The data at page 30752 of the chunked certificate array. -/
def page30752 : RepresentativePage block root flagsPresent where
  representatives := Representatives30752.representativesPart
  coordinates := points30752
  checked := coordinatesOfList Representatives30752.representativesPart points30752 (by checked_rfl)
/-- The data at page 30784 of the chunked certificate array. -/
def page30784 : RepresentativePage block root flagsPresent where
  representatives := Representatives30784.representativesPart
  coordinates := points30784
  checked := coordinatesOfList Representatives30784.representativesPart points30784 (by checked_rfl)
/-- The data at page 30816 of the chunked certificate array. -/
def page30816 : RepresentativePage block root flagsPresent where
  representatives := Representatives30816.representativesPart
  coordinates := points30816
  checked := coordinatesOfList Representatives30816.representativesPart points30816 (by checked_rfl)
/-- The data at page 30848 of the chunked certificate array. -/
def page30848 : RepresentativePage block root flagsPresent where
  representatives := Representatives30848.representativesPart
  coordinates := points30848
  checked := coordinatesOfList Representatives30848.representativesPart points30848 (by checked_rfl)
/-- The data at page 30880 of the chunked certificate array. -/
def page30880 : RepresentativePage block root flagsPresent where
  representatives := Representatives30880.representativesPart
  coordinates := points30880
  checked := coordinatesOfList Representatives30880.representativesPart points30880 (by checked_rfl)
/-- The data at page 30912 of the chunked certificate array. -/
def page30912 : RepresentativePage block root flagsPresent where
  representatives := Representatives30912.representativesPart
  coordinates := points30912
  checked := coordinatesOfList Representatives30912.representativesPart points30912 (by checked_rfl)
/-- The data at page 30944 of the chunked certificate array. -/
def page30944 : RepresentativePage block root flagsPresent where
  representatives := Representatives30944.representativesPart
  coordinates := points30944
  checked := coordinatesOfList Representatives30944.representativesPart points30944 (by checked_rfl)
/-- The data at page 30976 of the chunked certificate array. -/
def page30976 : RepresentativePage block root flagsPresent where
  representatives := Representatives30976.representativesPart
  coordinates := points30976
  checked := coordinatesOfList Representatives30976.representativesPart points30976 (by checked_rfl)
/-- The data at page 31008 of the chunked certificate array. -/
def page31008 : RepresentativePage block root flagsPresent where
  representatives := Representatives31008.representativesPart
  coordinates := points31008
  checked := coordinatesOfList Representatives31008.representativesPart points31008 (by checked_rfl)
/-- The data at page 31040 of the chunked certificate array. -/
def page31040 : RepresentativePage block root flagsPresent where
  representatives := Representatives31040.representativesPart
  coordinates := points31040
  checked := coordinatesOfList Representatives31040.representativesPart points31040 (by checked_rfl)
/-- The data at page 31072 of the chunked certificate array. -/
def page31072 : RepresentativePage block root flagsPresent where
  representatives := Representatives31072.representativesPart
  coordinates := points31072
  checked := coordinatesOfList Representatives31072.representativesPart points31072 (by checked_rfl)
/-- The data at page 31104 of the chunked certificate array. -/
def page31104 : RepresentativePage block root flagsPresent where
  representatives := Representatives31104.representativesPart
  coordinates := points31104
  checked := coordinatesOfList Representatives31104.representativesPart points31104 (by checked_rfl)
/-- The data at page 31136 of the chunked certificate array. -/
def page31136 : RepresentativePage block root flagsPresent where
  representatives := Representatives31136.representativesPart
  coordinates := points31136
  checked := coordinatesOfList Representatives31136.representativesPart points31136 (by checked_rfl)
/-- The data at page 31168 of the chunked certificate array. -/
def page31168 : RepresentativePage block root flagsPresent where
  representatives := Representatives31168.representativesPart
  coordinates := points31168
  checked := coordinatesOfList Representatives31168.representativesPart points31168 (by checked_rfl)
/-- The data at page 31200 of the chunked certificate array. -/
def page31200 : RepresentativePage block root flagsPresent where
  representatives := Representatives31200.representativesPart
  coordinates := points31200
  checked := coordinatesOfList Representatives31200.representativesPart points31200 (by checked_rfl)
/-- The data at page 31232 of the chunked certificate array. -/
def page31232 : RepresentativePage block root flagsPresent where
  representatives := Representatives31232.representativesPart
  coordinates := points31232
  checked := coordinatesOfList Representatives31232.representativesPart points31232 (by checked_rfl)
/-- The data at page 31264 of the chunked certificate array. -/
def page31264 : RepresentativePage block root flagsPresent where
  representatives := Representatives31264.representativesPart
  coordinates := points31264
  checked := coordinatesOfList Representatives31264.representativesPart points31264 (by checked_rfl)
/-- The data at page 31296 of the chunked certificate array. -/
def page31296 : RepresentativePage block root flagsPresent where
  representatives := Representatives31296.representativesPart
  coordinates := points31296
  checked := coordinatesOfList Representatives31296.representativesPart points31296 (by checked_rfl)
/-- The data at page 31328 of the chunked certificate array. -/
def page31328 : RepresentativePage block root flagsPresent where
  representatives := Representatives31328.representativesPart
  coordinates := points31328
  checked := coordinatesOfList Representatives31328.representativesPart points31328 (by checked_rfl)
/-- The data at page 31360 of the chunked certificate array. -/
def page31360 : RepresentativePage block root flagsPresent where
  representatives := Representatives31360.representativesPart
  coordinates := points31360
  checked := coordinatesOfList Representatives31360.representativesPart points31360 (by checked_rfl)
/-- The data at page 31392 of the chunked certificate array. -/
def page31392 : RepresentativePage block root flagsPresent where
  representatives := Representatives31392.representativesPart
  coordinates := points31392
  checked := coordinatesOfList Representatives31392.representativesPart points31392 (by checked_rfl)
/-- The data at page 31424 of the chunked certificate array. -/
def page31424 : RepresentativePage block root flagsPresent where
  representatives := Representatives31424.representativesPart
  coordinates := points31424
  checked := coordinatesOfList Representatives31424.representativesPart points31424 (by checked_rfl)
/-- The data at page 31456 of the chunked certificate array. -/
def page31456 : RepresentativePage block root flagsPresent where
  representatives := Representatives31456.representativesPart
  coordinates := points31456
  checked := coordinatesOfList Representatives31456.representativesPart points31456 (by checked_rfl)
/-- The data at page 31488 of the chunked certificate array. -/
def page31488 : RepresentativePage block root flagsPresent where
  representatives := Representatives31488.representativesPart
  coordinates := points31488
  checked := coordinatesOfList Representatives31488.representativesPart points31488 (by checked_rfl)
/-- The data at page 31520 of the chunked certificate array. -/
def page31520 : RepresentativePage block root flagsPresent where
  representatives := Representatives31520.representativesPart
  coordinates := points31520
  checked := coordinatesOfList Representatives31520.representativesPart points31520 (by checked_rfl)
/-- The data at page 31552 of the chunked certificate array. -/
def page31552 : RepresentativePage block root flagsPresent where
  representatives := Representatives31552.representativesPart
  coordinates := points31552
  checked := coordinatesOfList Representatives31552.representativesPart points31552 (by checked_rfl)
/-- The data at page 31584 of the chunked certificate array. -/
def page31584 : RepresentativePage block root flagsPresent where
  representatives := Representatives31584.representativesPart
  coordinates := points31584
  checked := coordinatesOfList Representatives31584.representativesPart points31584 (by checked_rfl)
/-- The data at page 31616 of the chunked certificate array. -/
def page31616 : RepresentativePage block root flagsPresent where
  representatives := Representatives31616.representativesPart
  coordinates := points31616
  checked := coordinatesOfList Representatives31616.representativesPart points31616 (by checked_rfl)
/-- The data at page 31648 of the chunked certificate array. -/
def page31648 : RepresentativePage block root flagsPresent where
  representatives := Representatives31648.representativesPart
  coordinates := points31648
  checked := coordinatesOfList Representatives31648.representativesPart points31648 (by checked_rfl)
/-- The data at page 31680 of the chunked certificate array. -/
def page31680 : RepresentativePage block root flagsPresent where
  representatives := Representatives31680.representativesPart
  coordinates := points31680
  checked := coordinatesOfList Representatives31680.representativesPart points31680 (by checked_rfl)
/-- The data at page 31712 of the chunked certificate array. -/
def page31712 : RepresentativePage block root flagsPresent where
  representatives := Representatives31712.representativesPart
  coordinates := points31712
  checked := coordinatesOfList Representatives31712.representativesPart points31712 (by checked_rfl)
/-- The data at page 31744 of the chunked certificate array. -/
def page31744 : RepresentativePage block root flagsPresent where
  representatives := Representatives31744.representativesPart
  coordinates := points31744
  checked := coordinatesOfList Representatives31744.representativesPart points31744 (by checked_rfl)
/-- The data at page 31776 of the chunked certificate array. -/
def page31776 : RepresentativePage block root flagsPresent where
  representatives := Representatives31776.representativesPart
  coordinates := points31776
  checked := coordinatesOfList Representatives31776.representativesPart points31776 (by checked_rfl)
/-- The data at page 31808 of the chunked certificate array. -/
def page31808 : RepresentativePage block root flagsPresent where
  representatives := Representatives31808.representativesPart
  coordinates := points31808
  checked := coordinatesOfList Representatives31808.representativesPart points31808 (by checked_rfl)
/-- The data at page 31840 of the chunked certificate array. -/
def page31840 : RepresentativePage block root flagsPresent where
  representatives := Representatives31840.representativesPart
  coordinates := points31840
  checked := coordinatesOfList Representatives31840.representativesPart points31840 (by checked_rfl)
/-- The data at page 31872 of the chunked certificate array. -/
def page31872 : RepresentativePage block root flagsPresent where
  representatives := Representatives31872.representativesPart
  coordinates := points31872
  checked := coordinatesOfList Representatives31872.representativesPart points31872 (by checked_rfl)
/-- The data at page 31904 of the chunked certificate array. -/
def page31904 : RepresentativePage block root flagsPresent where
  representatives := Representatives31904.representativesPart
  coordinates := points31904
  checked := coordinatesOfList Representatives31904.representativesPart points31904 (by checked_rfl)
/-- The data at page 31936 of the chunked certificate array. -/
def page31936 : RepresentativePage block root flagsPresent where
  representatives := Representatives31936.representativesPart
  coordinates := points31936
  checked := coordinatesOfList Representatives31936.representativesPart points31936 (by checked_rfl)
/-- The data at page 31968 of the chunked certificate array. -/
def page31968 : RepresentativePage block root flagsPresent where
  representatives := Representatives31968.representativesPart
  coordinates := points31968
  checked := coordinatesOfList Representatives31968.representativesPart points31968 (by checked_rfl)
/-- The data at page 32000 of the chunked certificate array. -/
def page32000 : RepresentativePage block root flagsPresent where
  representatives := Representatives32000.representativesPart
  coordinates := points32000
  checked := coordinatesOfList Representatives32000.representativesPart points32000 (by checked_rfl)
/-- The data at page 32032 of the chunked certificate array. -/
def page32032 : RepresentativePage block root flagsPresent where
  representatives := Representatives32032.representativesPart
  coordinates := points32032
  checked := coordinatesOfList Representatives32032.representativesPart points32032 (by checked_rfl)
/-- The data at page 32064 of the chunked certificate array. -/
def page32064 : RepresentativePage block root flagsPresent where
  representatives := Representatives32064.representativesPart
  coordinates := points32064
  checked := coordinatesOfList Representatives32064.representativesPart points32064 (by checked_rfl)
/-- The data at page 32096 of the chunked certificate array. -/
def page32096 : RepresentativePage block root flagsPresent where
  representatives := Representatives32096.representativesPart
  coordinates := points32096
  checked := coordinatesOfList Representatives32096.representativesPart points32096 (by checked_rfl)
/-- The data at page 32128 of the chunked certificate array. -/
def page32128 : RepresentativePage block root flagsPresent where
  representatives := Representatives32128.representativesPart
  coordinates := points32128
  checked := coordinatesOfList Representatives32128.representativesPart points32128 (by checked_rfl)
/-- The data at page 32160 of the chunked certificate array. -/
def page32160 : RepresentativePage block root flagsPresent where
  representatives := Representatives32160.representativesPart
  coordinates := points32160
  checked := coordinatesOfList Representatives32160.representativesPart points32160 (by checked_rfl)
/-- The data at page 32192 of the chunked certificate array. -/
def page32192 : RepresentativePage block root flagsPresent where
  representatives := Representatives32192.representativesPart
  coordinates := points32192
  checked := coordinatesOfList Representatives32192.representativesPart points32192 (by checked_rfl)
/-- The data at page 32224 of the chunked certificate array. -/
def page32224 : RepresentativePage block root flagsPresent where
  representatives := Representatives32224.representativesPart
  coordinates := points32224
  checked := coordinatesOfList Representatives32224.representativesPart points32224 (by checked_rfl)
/-- The data at page 32256 of the chunked certificate array. -/
def page32256 : RepresentativePage block root flagsPresent where
  representatives := Representatives32256.representativesPart
  coordinates := points32256
  checked := coordinatesOfList Representatives32256.representativesPart points32256 (by checked_rfl)
/-- The data at page 32288 of the chunked certificate array. -/
def page32288 : RepresentativePage block root flagsPresent where
  representatives := Representatives32288.representativesPart
  coordinates := points32288
  checked := coordinatesOfList Representatives32288.representativesPart points32288 (by checked_rfl)
/-- The data at page 32320 of the chunked certificate array. -/
def page32320 : RepresentativePage block root flagsPresent where
  representatives := Representatives32320.representativesPart
  coordinates := points32320
  checked := coordinatesOfList Representatives32320.representativesPart points32320 (by checked_rfl)
/-- The data at page 32352 of the chunked certificate array. -/
def page32352 : RepresentativePage block root flagsPresent where
  representatives := Representatives32352.representativesPart
  coordinates := points32352
  checked := coordinatesOfList Representatives32352.representativesPart points32352 (by checked_rfl)
/-- The data at page 32384 of the chunked certificate array. -/
def page32384 : RepresentativePage block root flagsPresent where
  representatives := Representatives32384.representativesPart
  coordinates := points32384
  checked := coordinatesOfList Representatives32384.representativesPart points32384 (by checked_rfl)
/-- The data at page 32416 of the chunked certificate array. -/
def page32416 : RepresentativePage block root flagsPresent where
  representatives := Representatives32416.representativesPart
  coordinates := points32416
  checked := coordinatesOfList Representatives32416.representativesPart points32416 (by checked_rfl)
/-- The data at page 32448 of the chunked certificate array. -/
def page32448 : RepresentativePage block root flagsPresent where
  representatives := Representatives32448.representativesPart
  coordinates := points32448
  checked := coordinatesOfList Representatives32448.representativesPart points32448 (by checked_rfl)
/-- The data at page 32480 of the chunked certificate array. -/
def page32480 : RepresentativePage block root flagsPresent where
  representatives := Representatives32480.representativesPart
  coordinates := points32480
  checked := coordinatesOfList Representatives32480.representativesPart points32480 (by checked_rfl)
/-- The data at page 32512 of the chunked certificate array. -/
def page32512 : RepresentativePage block root flagsPresent where
  representatives := Representatives32512.representativesPart
  coordinates := points32512
  checked := coordinatesOfList Representatives32512.representativesPart points32512 (by checked_rfl)
/-- The data at page 32544 of the chunked certificate array. -/
def page32544 : RepresentativePage block root flagsPresent where
  representatives := Representatives32544.representativesPart
  coordinates := points32544
  checked := coordinatesOfList Representatives32544.representativesPart points32544 (by checked_rfl)
/-- The data at page 32576 of the chunked certificate array. -/
def page32576 : RepresentativePage block root flagsPresent where
  representatives := Representatives32576.representativesPart
  coordinates := points32576
  checked := coordinatesOfList Representatives32576.representativesPart points32576 (by checked_rfl)
/-- The data at page 32608 of the chunked certificate array. -/
def page32608 : RepresentativePage block root flagsPresent where
  representatives := Representatives32608.representativesPart
  coordinates := points32608
  checked := coordinatesOfList Representatives32608.representativesPart points32608 (by checked_rfl)
/-- The data at page 32640 of the chunked certificate array. -/
def page32640 : RepresentativePage block root flagsPresent where
  representatives := Representatives32640.representativesPart
  coordinates := points32640
  checked := coordinatesOfList Representatives32640.representativesPart points32640 (by checked_rfl)
/-- The data at page 32672 of the chunked certificate array. -/
def page32672 : RepresentativePage block root flagsPresent where
  representatives := Representatives32672.representativesPart
  coordinates := points32672
  checked := coordinatesOfList Representatives32672.representativesPart points32672 (by checked_rfl)
/-- The data at page 32704 of the chunked certificate array. -/
def page32704 : RepresentativePage block root flagsPresent where
  representatives := Representatives32704.representativesPart
  coordinates := points32704
  checked := coordinatesOfList Representatives32704.representativesPart points32704 (by checked_rfl)
/-- The data at page 32736 of the chunked certificate array. -/
def page32736 : RepresentativePage block root flagsPresent where
  representatives := Representatives32736.representativesPart
  coordinates := points32736
  checked := coordinatesOfList Representatives32736.representativesPart points32736 (by checked_rfl)

/-- The checked representative pages from 30720 to 32736, in row order. -/
def pagesFrom30720 : Array (RepresentativePage block root flagsPresent) :=
  #[page30720, page30752, page30784, page30816, page30848, page30880, page30912, page30944,
    page30976, page31008, page31040, page31072, page31104, page31136, page31168, page31200,
    page31232, page31264, page31296, page31328, page31360, page31392, page31424, page31456,
    page31488, page31520, page31552, page31584, page31616, page31648, page31680, page31712,
    page31744, page31776, page31808, page31840, page31872, page31904, page31936, page31968,
    page32000, page32032, page32064, page32096, page32128, page32160, page32192, page32224,
    page32256, page32288, page32320, page32352, page32384, page32416, page32448, page32480,
    page32512, page32544, page32576, page32608, page32640, page32672, page32704, page32736]

theorem coordinatesFrom30720 :
    pagesFrom30720.map (fun page => page.coordinates) = numericFrom30720 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block345

end
