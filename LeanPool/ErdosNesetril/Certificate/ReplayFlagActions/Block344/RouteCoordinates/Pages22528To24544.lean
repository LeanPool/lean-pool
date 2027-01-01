/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock344.B0054
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock344.B0063
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 704 through 767 of block 344. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block344

open EN.Certificate.ReplayGluingRows.Block344 VerifiedFlagAction

/-- The data at page 22528 of the chunked certificate array. -/
def page22528 : RepresentativePage block root flagsPresent where
  representatives := Representatives22528.representativesPart
  coordinates := points22528
  checked := coordinatesOfList Representatives22528.representativesPart points22528 (by checked_rfl)
/-- The data at page 22560 of the chunked certificate array. -/
def page22560 : RepresentativePage block root flagsPresent where
  representatives := Representatives22560.representativesPart
  coordinates := points22560
  checked := coordinatesOfList Representatives22560.representativesPart points22560 (by checked_rfl)
/-- The data at page 22592 of the chunked certificate array. -/
def page22592 : RepresentativePage block root flagsPresent where
  representatives := Representatives22592.representativesPart
  coordinates := points22592
  checked := coordinatesOfList Representatives22592.representativesPart points22592 (by checked_rfl)
/-- The data at page 22624 of the chunked certificate array. -/
def page22624 : RepresentativePage block root flagsPresent where
  representatives := Representatives22624.representativesPart
  coordinates := points22624
  checked := coordinatesOfList Representatives22624.representativesPart points22624 (by checked_rfl)
/-- The data at page 22656 of the chunked certificate array. -/
def page22656 : RepresentativePage block root flagsPresent where
  representatives := Representatives22656.representativesPart
  coordinates := points22656
  checked := coordinatesOfList Representatives22656.representativesPart points22656 (by checked_rfl)
/-- The data at page 22688 of the chunked certificate array. -/
def page22688 : RepresentativePage block root flagsPresent where
  representatives := Representatives22688.representativesPart
  coordinates := points22688
  checked := coordinatesOfList Representatives22688.representativesPart points22688 (by checked_rfl)
/-- The data at page 22720 of the chunked certificate array. -/
def page22720 : RepresentativePage block root flagsPresent where
  representatives := Representatives22720.representativesPart
  coordinates := points22720
  checked := coordinatesOfList Representatives22720.representativesPart points22720 (by checked_rfl)
/-- The data at page 22752 of the chunked certificate array. -/
def page22752 : RepresentativePage block root flagsPresent where
  representatives := Representatives22752.representativesPart
  coordinates := points22752
  checked := coordinatesOfList Representatives22752.representativesPart points22752 (by checked_rfl)
/-- The data at page 22784 of the chunked certificate array. -/
def page22784 : RepresentativePage block root flagsPresent where
  representatives := Representatives22784.representativesPart
  coordinates := points22784
  checked := coordinatesOfList Representatives22784.representativesPart points22784 (by checked_rfl)
/-- The data at page 22816 of the chunked certificate array. -/
def page22816 : RepresentativePage block root flagsPresent where
  representatives := Representatives22816.representativesPart
  coordinates := points22816
  checked := coordinatesOfList Representatives22816.representativesPart points22816 (by checked_rfl)
/-- The data at page 22848 of the chunked certificate array. -/
def page22848 : RepresentativePage block root flagsPresent where
  representatives := Representatives22848.representativesPart
  coordinates := points22848
  checked := coordinatesOfList Representatives22848.representativesPart points22848 (by checked_rfl)
/-- The data at page 22880 of the chunked certificate array. -/
def page22880 : RepresentativePage block root flagsPresent where
  representatives := Representatives22880.representativesPart
  coordinates := points22880
  checked := coordinatesOfList Representatives22880.representativesPart points22880 (by checked_rfl)
/-- The data at page 22912 of the chunked certificate array. -/
def page22912 : RepresentativePage block root flagsPresent where
  representatives := Representatives22912.representativesPart
  coordinates := points22912
  checked := coordinatesOfList Representatives22912.representativesPart points22912 (by checked_rfl)
/-- The data at page 22944 of the chunked certificate array. -/
def page22944 : RepresentativePage block root flagsPresent where
  representatives := Representatives22944.representativesPart
  coordinates := points22944
  checked := coordinatesOfList Representatives22944.representativesPart points22944 (by checked_rfl)
/-- The data at page 22976 of the chunked certificate array. -/
def page22976 : RepresentativePage block root flagsPresent where
  representatives := Representatives22976.representativesPart
  coordinates := points22976
  checked := coordinatesOfList Representatives22976.representativesPart points22976 (by checked_rfl)
/-- The data at page 23008 of the chunked certificate array. -/
def page23008 : RepresentativePage block root flagsPresent where
  representatives := Representatives23008.representativesPart
  coordinates := points23008
  checked := coordinatesOfList Representatives23008.representativesPart points23008 (by checked_rfl)
/-- The data at page 23040 of the chunked certificate array. -/
def page23040 : RepresentativePage block root flagsPresent where
  representatives := Representatives23040.representativesPart
  coordinates := points23040
  checked := coordinatesOfList Representatives23040.representativesPart points23040 (by checked_rfl)
/-- The data at page 23072 of the chunked certificate array. -/
def page23072 : RepresentativePage block root flagsPresent where
  representatives := Representatives23072.representativesPart
  coordinates := points23072
  checked := coordinatesOfList Representatives23072.representativesPart points23072 (by checked_rfl)
/-- The data at page 23104 of the chunked certificate array. -/
def page23104 : RepresentativePage block root flagsPresent where
  representatives := Representatives23104.representativesPart
  coordinates := points23104
  checked := coordinatesOfList Representatives23104.representativesPart points23104 (by checked_rfl)
/-- The data at page 23136 of the chunked certificate array. -/
def page23136 : RepresentativePage block root flagsPresent where
  representatives := Representatives23136.representativesPart
  coordinates := points23136
  checked := coordinatesOfList Representatives23136.representativesPart points23136 (by checked_rfl)
/-- The data at page 23168 of the chunked certificate array. -/
def page23168 : RepresentativePage block root flagsPresent where
  representatives := Representatives23168.representativesPart
  coordinates := points23168
  checked := coordinatesOfList Representatives23168.representativesPart points23168 (by checked_rfl)
/-- The data at page 23200 of the chunked certificate array. -/
def page23200 : RepresentativePage block root flagsPresent where
  representatives := Representatives23200.representativesPart
  coordinates := points23200
  checked := coordinatesOfList Representatives23200.representativesPart points23200 (by checked_rfl)
/-- The data at page 23232 of the chunked certificate array. -/
def page23232 : RepresentativePage block root flagsPresent where
  representatives := Representatives23232.representativesPart
  coordinates := points23232
  checked := coordinatesOfList Representatives23232.representativesPart points23232 (by checked_rfl)
/-- The data at page 23264 of the chunked certificate array. -/
def page23264 : RepresentativePage block root flagsPresent where
  representatives := Representatives23264.representativesPart
  coordinates := points23264
  checked := coordinatesOfList Representatives23264.representativesPart points23264 (by checked_rfl)
/-- The data at page 23296 of the chunked certificate array. -/
def page23296 : RepresentativePage block root flagsPresent where
  representatives := Representatives23296.representativesPart
  coordinates := points23296
  checked := coordinatesOfList Representatives23296.representativesPart points23296 (by checked_rfl)
/-- The data at page 23328 of the chunked certificate array. -/
def page23328 : RepresentativePage block root flagsPresent where
  representatives := Representatives23328.representativesPart
  coordinates := points23328
  checked := coordinatesOfList Representatives23328.representativesPart points23328 (by checked_rfl)
/-- The data at page 23360 of the chunked certificate array. -/
def page23360 : RepresentativePage block root flagsPresent where
  representatives := Representatives23360.representativesPart
  coordinates := points23360
  checked := coordinatesOfList Representatives23360.representativesPart points23360 (by checked_rfl)
/-- The data at page 23392 of the chunked certificate array. -/
def page23392 : RepresentativePage block root flagsPresent where
  representatives := Representatives23392.representativesPart
  coordinates := points23392
  checked := coordinatesOfList Representatives23392.representativesPart points23392 (by checked_rfl)
/-- The data at page 23424 of the chunked certificate array. -/
def page23424 : RepresentativePage block root flagsPresent where
  representatives := Representatives23424.representativesPart
  coordinates := points23424
  checked := coordinatesOfList Representatives23424.representativesPart points23424 (by checked_rfl)
/-- The data at page 23456 of the chunked certificate array. -/
def page23456 : RepresentativePage block root flagsPresent where
  representatives := Representatives23456.representativesPart
  coordinates := points23456
  checked := coordinatesOfList Representatives23456.representativesPart points23456 (by checked_rfl)
/-- The data at page 23488 of the chunked certificate array. -/
def page23488 : RepresentativePage block root flagsPresent where
  representatives := Representatives23488.representativesPart
  coordinates := points23488
  checked := coordinatesOfList Representatives23488.representativesPart points23488 (by checked_rfl)
/-- The data at page 23520 of the chunked certificate array. -/
def page23520 : RepresentativePage block root flagsPresent where
  representatives := Representatives23520.representativesPart
  coordinates := points23520
  checked := coordinatesOfList Representatives23520.representativesPart points23520 (by checked_rfl)
/-- The data at page 23552 of the chunked certificate array. -/
def page23552 : RepresentativePage block root flagsPresent where
  representatives := Representatives23552.representativesPart
  coordinates := points23552
  checked := coordinatesOfList Representatives23552.representativesPart points23552 (by checked_rfl)
/-- The data at page 23584 of the chunked certificate array. -/
def page23584 : RepresentativePage block root flagsPresent where
  representatives := Representatives23584.representativesPart
  coordinates := points23584
  checked := coordinatesOfList Representatives23584.representativesPart points23584 (by checked_rfl)
/-- The data at page 23616 of the chunked certificate array. -/
def page23616 : RepresentativePage block root flagsPresent where
  representatives := Representatives23616.representativesPart
  coordinates := points23616
  checked := coordinatesOfList Representatives23616.representativesPart points23616 (by checked_rfl)
/-- The data at page 23648 of the chunked certificate array. -/
def page23648 : RepresentativePage block root flagsPresent where
  representatives := Representatives23648.representativesPart
  coordinates := points23648
  checked := coordinatesOfList Representatives23648.representativesPart points23648 (by checked_rfl)
/-- The data at page 23680 of the chunked certificate array. -/
def page23680 : RepresentativePage block root flagsPresent where
  representatives := Representatives23680.representativesPart
  coordinates := points23680
  checked := coordinatesOfList Representatives23680.representativesPart points23680 (by checked_rfl)
/-- The data at page 23712 of the chunked certificate array. -/
def page23712 : RepresentativePage block root flagsPresent where
  representatives := Representatives23712.representativesPart
  coordinates := points23712
  checked := coordinatesOfList Representatives23712.representativesPart points23712 (by checked_rfl)
/-- The data at page 23744 of the chunked certificate array. -/
def page23744 : RepresentativePage block root flagsPresent where
  representatives := Representatives23744.representativesPart
  coordinates := points23744
  checked := coordinatesOfList Representatives23744.representativesPart points23744 (by checked_rfl)
/-- The data at page 23776 of the chunked certificate array. -/
def page23776 : RepresentativePage block root flagsPresent where
  representatives := Representatives23776.representativesPart
  coordinates := points23776
  checked := coordinatesOfList Representatives23776.representativesPart points23776 (by checked_rfl)
/-- The data at page 23808 of the chunked certificate array. -/
def page23808 : RepresentativePage block root flagsPresent where
  representatives := Representatives23808.representativesPart
  coordinates := points23808
  checked := coordinatesOfList Representatives23808.representativesPart points23808 (by checked_rfl)
/-- The data at page 23840 of the chunked certificate array. -/
def page23840 : RepresentativePage block root flagsPresent where
  representatives := Representatives23840.representativesPart
  coordinates := points23840
  checked := coordinatesOfList Representatives23840.representativesPart points23840 (by checked_rfl)
/-- The data at page 23872 of the chunked certificate array. -/
def page23872 : RepresentativePage block root flagsPresent where
  representatives := Representatives23872.representativesPart
  coordinates := points23872
  checked := coordinatesOfList Representatives23872.representativesPart points23872 (by checked_rfl)
/-- The data at page 23904 of the chunked certificate array. -/
def page23904 : RepresentativePage block root flagsPresent where
  representatives := Representatives23904.representativesPart
  coordinates := points23904
  checked := coordinatesOfList Representatives23904.representativesPart points23904 (by checked_rfl)
/-- The data at page 23936 of the chunked certificate array. -/
def page23936 : RepresentativePage block root flagsPresent where
  representatives := Representatives23936.representativesPart
  coordinates := points23936
  checked := coordinatesOfList Representatives23936.representativesPart points23936 (by checked_rfl)
/-- The data at page 23968 of the chunked certificate array. -/
def page23968 : RepresentativePage block root flagsPresent where
  representatives := Representatives23968.representativesPart
  coordinates := points23968
  checked := coordinatesOfList Representatives23968.representativesPart points23968 (by checked_rfl)
/-- The data at page 24000 of the chunked certificate array. -/
def page24000 : RepresentativePage block root flagsPresent where
  representatives := Representatives24000.representativesPart
  coordinates := points24000
  checked := coordinatesOfList Representatives24000.representativesPart points24000 (by checked_rfl)
/-- The data at page 24032 of the chunked certificate array. -/
def page24032 : RepresentativePage block root flagsPresent where
  representatives := Representatives24032.representativesPart
  coordinates := points24032
  checked := coordinatesOfList Representatives24032.representativesPart points24032 (by checked_rfl)
/-- The data at page 24064 of the chunked certificate array. -/
def page24064 : RepresentativePage block root flagsPresent where
  representatives := Representatives24064.representativesPart
  coordinates := points24064
  checked := coordinatesOfList Representatives24064.representativesPart points24064 (by checked_rfl)
/-- The data at page 24096 of the chunked certificate array. -/
def page24096 : RepresentativePage block root flagsPresent where
  representatives := Representatives24096.representativesPart
  coordinates := points24096
  checked := coordinatesOfList Representatives24096.representativesPart points24096 (by checked_rfl)
/-- The data at page 24128 of the chunked certificate array. -/
def page24128 : RepresentativePage block root flagsPresent where
  representatives := Representatives24128.representativesPart
  coordinates := points24128
  checked := coordinatesOfList Representatives24128.representativesPart points24128 (by checked_rfl)
/-- The data at page 24160 of the chunked certificate array. -/
def page24160 : RepresentativePage block root flagsPresent where
  representatives := Representatives24160.representativesPart
  coordinates := points24160
  checked := coordinatesOfList Representatives24160.representativesPart points24160 (by checked_rfl)
/-- The data at page 24192 of the chunked certificate array. -/
def page24192 : RepresentativePage block root flagsPresent where
  representatives := Representatives24192.representativesPart
  coordinates := points24192
  checked := coordinatesOfList Representatives24192.representativesPart points24192 (by checked_rfl)
/-- The data at page 24224 of the chunked certificate array. -/
def page24224 : RepresentativePage block root flagsPresent where
  representatives := Representatives24224.representativesPart
  coordinates := points24224
  checked := coordinatesOfList Representatives24224.representativesPart points24224 (by checked_rfl)
/-- The data at page 24256 of the chunked certificate array. -/
def page24256 : RepresentativePage block root flagsPresent where
  representatives := Representatives24256.representativesPart
  coordinates := points24256
  checked := coordinatesOfList Representatives24256.representativesPart points24256 (by checked_rfl)
/-- The data at page 24288 of the chunked certificate array. -/
def page24288 : RepresentativePage block root flagsPresent where
  representatives := Representatives24288.representativesPart
  coordinates := points24288
  checked := coordinatesOfList Representatives24288.representativesPart points24288 (by checked_rfl)
/-- The data at page 24320 of the chunked certificate array. -/
def page24320 : RepresentativePage block root flagsPresent where
  representatives := Representatives24320.representativesPart
  coordinates := points24320
  checked := coordinatesOfList Representatives24320.representativesPart points24320 (by checked_rfl)
/-- The data at page 24352 of the chunked certificate array. -/
def page24352 : RepresentativePage block root flagsPresent where
  representatives := Representatives24352.representativesPart
  coordinates := points24352
  checked := coordinatesOfList Representatives24352.representativesPart points24352 (by checked_rfl)
/-- The data at page 24384 of the chunked certificate array. -/
def page24384 : RepresentativePage block root flagsPresent where
  representatives := Representatives24384.representativesPart
  coordinates := points24384
  checked := coordinatesOfList Representatives24384.representativesPart points24384 (by checked_rfl)
/-- The data at page 24416 of the chunked certificate array. -/
def page24416 : RepresentativePage block root flagsPresent where
  representatives := Representatives24416.representativesPart
  coordinates := points24416
  checked := coordinatesOfList Representatives24416.representativesPart points24416 (by checked_rfl)
/-- The data at page 24448 of the chunked certificate array. -/
def page24448 : RepresentativePage block root flagsPresent where
  representatives := Representatives24448.representativesPart
  coordinates := points24448
  checked := coordinatesOfList Representatives24448.representativesPart points24448 (by checked_rfl)
/-- The data at page 24480 of the chunked certificate array. -/
def page24480 : RepresentativePage block root flagsPresent where
  representatives := Representatives24480.representativesPart
  coordinates := points24480
  checked := coordinatesOfList Representatives24480.representativesPart points24480 (by checked_rfl)
/-- The data at page 24512 of the chunked certificate array. -/
def page24512 : RepresentativePage block root flagsPresent where
  representatives := Representatives24512.representativesPart
  coordinates := points24512
  checked := coordinatesOfList Representatives24512.representativesPart points24512 (by checked_rfl)
/-- The data at page 24544 of the chunked certificate array. -/
def page24544 : RepresentativePage block root flagsPresent where
  representatives := Representatives24544.representativesPart
  coordinates := points24544
  checked := coordinatesOfList Representatives24544.representativesPart points24544 (by checked_rfl)

/-- The checked representative pages from 22528 to 24544, in row order. -/
def pagesFrom22528 : Array (RepresentativePage block root flagsPresent) :=
  #[page22528, page22560, page22592, page22624, page22656, page22688, page22720, page22752,
    page22784, page22816, page22848, page22880, page22912, page22944, page22976, page23008,
    page23040, page23072, page23104, page23136, page23168, page23200, page23232, page23264,
    page23296, page23328, page23360, page23392, page23424, page23456, page23488, page23520,
    page23552, page23584, page23616, page23648, page23680, page23712, page23744, page23776,
    page23808, page23840, page23872, page23904, page23936, page23968, page24000, page24032,
    page24064, page24096, page24128, page24160, page24192, page24224, page24256, page24288,
    page24320, page24352, page24384, page24416, page24448, page24480, page24512, page24544]

/-- The numerical coordinates from pages 22528 to 24544, in the same order. -/
def numericFrom22528 : Array (Array (ℕ × ℕ)) :=
  #[points22528, points22560, points22592, points22624, points22656, points22688, points22720,
    points22752, points22784, points22816, points22848, points22880, points22912, points22944,
    points22976, points23008, points23040, points23072, points23104, points23136, points23168,
    points23200, points23232, points23264, points23296, points23328, points23360, points23392,
    points23424, points23456, points23488, points23520, points23552, points23584, points23616,
    points23648, points23680, points23712, points23744, points23776, points23808, points23840,
    points23872, points23904, points23936, points23968, points24000, points24032, points24064,
    points24096, points24128, points24160, points24192, points24224, points24256, points24288,
    points24320, points24352, points24384, points24416, points24448, points24480, points24512,
    points24544]

theorem coordinatesFrom22528 :
    pagesFrom22528.map (fun page => page.coordinates) = numericFrom22528 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block344

end
