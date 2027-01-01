/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block339.PageCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock339.B0018
public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock339.B0024
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 576 through 639 of block 339. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block339

open EN.Certificate.ReplayGluingRows.Block339 VerifiedFlagAction

/-- The data at page 18432 of the chunked certificate array. -/
def page18432 : RepresentativePage block root flagsPresent where
  representatives := Representatives18432.representativesPart
  coordinates := points18432
  checked := coordinatesOfList Representatives18432.representativesPart points18432 (by checked_rfl)
/-- The data at page 18464 of the chunked certificate array. -/
def page18464 : RepresentativePage block root flagsPresent where
  representatives := Representatives18464.representativesPart
  coordinates := points18464
  checked := coordinatesOfList Representatives18464.representativesPart points18464 (by checked_rfl)
/-- The data at page 18496 of the chunked certificate array. -/
def page18496 : RepresentativePage block root flagsPresent where
  representatives := Representatives18496.representativesPart
  coordinates := points18496
  checked := coordinatesOfList Representatives18496.representativesPart points18496 (by checked_rfl)
/-- The data at page 18528 of the chunked certificate array. -/
def page18528 : RepresentativePage block root flagsPresent where
  representatives := Representatives18528.representativesPart
  coordinates := points18528
  checked := coordinatesOfList Representatives18528.representativesPart points18528 (by checked_rfl)
/-- The data at page 18560 of the chunked certificate array. -/
def page18560 : RepresentativePage block root flagsPresent where
  representatives := Representatives18560.representativesPart
  coordinates := points18560
  checked := coordinatesOfList Representatives18560.representativesPart points18560 (by checked_rfl)
/-- The data at page 18592 of the chunked certificate array. -/
def page18592 : RepresentativePage block root flagsPresent where
  representatives := Representatives18592.representativesPart
  coordinates := points18592
  checked := coordinatesOfList Representatives18592.representativesPart points18592 (by checked_rfl)
/-- The data at page 18624 of the chunked certificate array. -/
def page18624 : RepresentativePage block root flagsPresent where
  representatives := Representatives18624.representativesPart
  coordinates := points18624
  checked := coordinatesOfList Representatives18624.representativesPart points18624 (by checked_rfl)
/-- The data at page 18656 of the chunked certificate array. -/
def page18656 : RepresentativePage block root flagsPresent where
  representatives := Representatives18656.representativesPart
  coordinates := points18656
  checked := coordinatesOfList Representatives18656.representativesPart points18656 (by checked_rfl)
/-- The data at page 18688 of the chunked certificate array. -/
def page18688 : RepresentativePage block root flagsPresent where
  representatives := Representatives18688.representativesPart
  coordinates := points18688
  checked := coordinatesOfList Representatives18688.representativesPart points18688 (by checked_rfl)
/-- The data at page 18720 of the chunked certificate array. -/
def page18720 : RepresentativePage block root flagsPresent where
  representatives := Representatives18720.representativesPart
  coordinates := points18720
  checked := coordinatesOfList Representatives18720.representativesPart points18720 (by checked_rfl)
/-- The data at page 18752 of the chunked certificate array. -/
def page18752 : RepresentativePage block root flagsPresent where
  representatives := Representatives18752.representativesPart
  coordinates := points18752
  checked := coordinatesOfList Representatives18752.representativesPart points18752 (by checked_rfl)
/-- The data at page 18784 of the chunked certificate array. -/
def page18784 : RepresentativePage block root flagsPresent where
  representatives := Representatives18784.representativesPart
  coordinates := points18784
  checked := coordinatesOfList Representatives18784.representativesPart points18784 (by checked_rfl)
/-- The data at page 18816 of the chunked certificate array. -/
def page18816 : RepresentativePage block root flagsPresent where
  representatives := Representatives18816.representativesPart
  coordinates := points18816
  checked := coordinatesOfList Representatives18816.representativesPart points18816 (by checked_rfl)
/-- The data at page 18848 of the chunked certificate array. -/
def page18848 : RepresentativePage block root flagsPresent where
  representatives := Representatives18848.representativesPart
  coordinates := points18848
  checked := coordinatesOfList Representatives18848.representativesPart points18848 (by checked_rfl)
/-- The data at page 18880 of the chunked certificate array. -/
def page18880 : RepresentativePage block root flagsPresent where
  representatives := Representatives18880.representativesPart
  coordinates := points18880
  checked := coordinatesOfList Representatives18880.representativesPart points18880 (by checked_rfl)
/-- The data at page 18912 of the chunked certificate array. -/
def page18912 : RepresentativePage block root flagsPresent where
  representatives := Representatives18912.representativesPart
  coordinates := points18912
  checked := coordinatesOfList Representatives18912.representativesPart points18912 (by checked_rfl)
/-- The data at page 18944 of the chunked certificate array. -/
def page18944 : RepresentativePage block root flagsPresent where
  representatives := Representatives18944.representativesPart
  coordinates := points18944
  checked := coordinatesOfList Representatives18944.representativesPart points18944 (by checked_rfl)
/-- The data at page 18976 of the chunked certificate array. -/
def page18976 : RepresentativePage block root flagsPresent where
  representatives := Representatives18976.representativesPart
  coordinates := points18976
  checked := coordinatesOfList Representatives18976.representativesPart points18976 (by checked_rfl)
/-- The data at page 19008 of the chunked certificate array. -/
def page19008 : RepresentativePage block root flagsPresent where
  representatives := Representatives19008.representativesPart
  coordinates := points19008
  checked := coordinatesOfList Representatives19008.representativesPart points19008 (by checked_rfl)
/-- The data at page 19040 of the chunked certificate array. -/
def page19040 : RepresentativePage block root flagsPresent where
  representatives := Representatives19040.representativesPart
  coordinates := points19040
  checked := coordinatesOfList Representatives19040.representativesPart points19040 (by checked_rfl)
/-- The data at page 19072 of the chunked certificate array. -/
def page19072 : RepresentativePage block root flagsPresent where
  representatives := Representatives19072.representativesPart
  coordinates := points19072
  checked := coordinatesOfList Representatives19072.representativesPart points19072 (by checked_rfl)
/-- The data at page 19104 of the chunked certificate array. -/
def page19104 : RepresentativePage block root flagsPresent where
  representatives := Representatives19104.representativesPart
  coordinates := points19104
  checked := coordinatesOfList Representatives19104.representativesPart points19104 (by checked_rfl)
/-- The data at page 19136 of the chunked certificate array. -/
def page19136 : RepresentativePage block root flagsPresent where
  representatives := Representatives19136.representativesPart
  coordinates := points19136
  checked := coordinatesOfList Representatives19136.representativesPart points19136 (by checked_rfl)
/-- The data at page 19168 of the chunked certificate array. -/
def page19168 : RepresentativePage block root flagsPresent where
  representatives := Representatives19168.representativesPart
  coordinates := points19168
  checked := coordinatesOfList Representatives19168.representativesPart points19168 (by checked_rfl)
/-- The data at page 19200 of the chunked certificate array. -/
def page19200 : RepresentativePage block root flagsPresent where
  representatives := Representatives19200.representativesPart
  coordinates := points19200
  checked := coordinatesOfList Representatives19200.representativesPart points19200 (by checked_rfl)
/-- The data at page 19232 of the chunked certificate array. -/
def page19232 : RepresentativePage block root flagsPresent where
  representatives := Representatives19232.representativesPart
  coordinates := points19232
  checked := coordinatesOfList Representatives19232.representativesPart points19232 (by checked_rfl)
/-- The data at page 19264 of the chunked certificate array. -/
def page19264 : RepresentativePage block root flagsPresent where
  representatives := Representatives19264.representativesPart
  coordinates := points19264
  checked := coordinatesOfList Representatives19264.representativesPart points19264 (by checked_rfl)
/-- The data at page 19296 of the chunked certificate array. -/
def page19296 : RepresentativePage block root flagsPresent where
  representatives := Representatives19296.representativesPart
  coordinates := points19296
  checked := coordinatesOfList Representatives19296.representativesPart points19296 (by checked_rfl)
/-- The data at page 19328 of the chunked certificate array. -/
def page19328 : RepresentativePage block root flagsPresent where
  representatives := Representatives19328.representativesPart
  coordinates := points19328
  checked := coordinatesOfList Representatives19328.representativesPart points19328 (by checked_rfl)
/-- The data at page 19360 of the chunked certificate array. -/
def page19360 : RepresentativePage block root flagsPresent where
  representatives := Representatives19360.representativesPart
  coordinates := points19360
  checked := coordinatesOfList Representatives19360.representativesPart points19360 (by checked_rfl)
/-- The data at page 19392 of the chunked certificate array. -/
def page19392 : RepresentativePage block root flagsPresent where
  representatives := Representatives19392.representativesPart
  coordinates := points19392
  checked := coordinatesOfList Representatives19392.representativesPart points19392 (by checked_rfl)
/-- The data at page 19424 of the chunked certificate array. -/
def page19424 : RepresentativePage block root flagsPresent where
  representatives := Representatives19424.representativesPart
  coordinates := points19424
  checked := coordinatesOfList Representatives19424.representativesPart points19424 (by checked_rfl)
/-- The data at page 19456 of the chunked certificate array. -/
def page19456 : RepresentativePage block root flagsPresent where
  representatives := Representatives19456.representativesPart
  coordinates := points19456
  checked := coordinatesOfList Representatives19456.representativesPart points19456 (by checked_rfl)
/-- The data at page 19488 of the chunked certificate array. -/
def page19488 : RepresentativePage block root flagsPresent where
  representatives := Representatives19488.representativesPart
  coordinates := points19488
  checked := coordinatesOfList Representatives19488.representativesPart points19488 (by checked_rfl)
/-- The data at page 19520 of the chunked certificate array. -/
def page19520 : RepresentativePage block root flagsPresent where
  representatives := Representatives19520.representativesPart
  coordinates := points19520
  checked := coordinatesOfList Representatives19520.representativesPart points19520 (by checked_rfl)
/-- The data at page 19552 of the chunked certificate array. -/
def page19552 : RepresentativePage block root flagsPresent where
  representatives := Representatives19552.representativesPart
  coordinates := points19552
  checked := coordinatesOfList Representatives19552.representativesPart points19552 (by checked_rfl)
/-- The data at page 19584 of the chunked certificate array. -/
def page19584 : RepresentativePage block root flagsPresent where
  representatives := Representatives19584.representativesPart
  coordinates := points19584
  checked := coordinatesOfList Representatives19584.representativesPart points19584 (by checked_rfl)
/-- The data at page 19616 of the chunked certificate array. -/
def page19616 : RepresentativePage block root flagsPresent where
  representatives := Representatives19616.representativesPart
  coordinates := points19616
  checked := coordinatesOfList Representatives19616.representativesPart points19616 (by checked_rfl)
/-- The data at page 19648 of the chunked certificate array. -/
def page19648 : RepresentativePage block root flagsPresent where
  representatives := Representatives19648.representativesPart
  coordinates := points19648
  checked := coordinatesOfList Representatives19648.representativesPart points19648 (by checked_rfl)
/-- The data at page 19680 of the chunked certificate array. -/
def page19680 : RepresentativePage block root flagsPresent where
  representatives := Representatives19680.representativesPart
  coordinates := points19680
  checked := coordinatesOfList Representatives19680.representativesPart points19680 (by checked_rfl)
/-- The data at page 19712 of the chunked certificate array. -/
def page19712 : RepresentativePage block root flagsPresent where
  representatives := Representatives19712.representativesPart
  coordinates := points19712
  checked := coordinatesOfList Representatives19712.representativesPart points19712 (by checked_rfl)
/-- The data at page 19744 of the chunked certificate array. -/
def page19744 : RepresentativePage block root flagsPresent where
  representatives := Representatives19744.representativesPart
  coordinates := points19744
  checked := coordinatesOfList Representatives19744.representativesPart points19744 (by checked_rfl)
/-- The data at page 19776 of the chunked certificate array. -/
def page19776 : RepresentativePage block root flagsPresent where
  representatives := Representatives19776.representativesPart
  coordinates := points19776
  checked := coordinatesOfList Representatives19776.representativesPart points19776 (by checked_rfl)
/-- The data at page 19808 of the chunked certificate array. -/
def page19808 : RepresentativePage block root flagsPresent where
  representatives := Representatives19808.representativesPart
  coordinates := points19808
  checked := coordinatesOfList Representatives19808.representativesPart points19808 (by checked_rfl)
/-- The data at page 19840 of the chunked certificate array. -/
def page19840 : RepresentativePage block root flagsPresent where
  representatives := Representatives19840.representativesPart
  coordinates := points19840
  checked := coordinatesOfList Representatives19840.representativesPart points19840 (by checked_rfl)
/-- The data at page 19872 of the chunked certificate array. -/
def page19872 : RepresentativePage block root flagsPresent where
  representatives := Representatives19872.representativesPart
  coordinates := points19872
  checked := coordinatesOfList Representatives19872.representativesPart points19872 (by checked_rfl)
/-- The data at page 19904 of the chunked certificate array. -/
def page19904 : RepresentativePage block root flagsPresent where
  representatives := Representatives19904.representativesPart
  coordinates := points19904
  checked := coordinatesOfList Representatives19904.representativesPart points19904 (by checked_rfl)
/-- The data at page 19936 of the chunked certificate array. -/
def page19936 : RepresentativePage block root flagsPresent where
  representatives := Representatives19936.representativesPart
  coordinates := points19936
  checked := coordinatesOfList Representatives19936.representativesPart points19936 (by checked_rfl)
/-- The data at page 19968 of the chunked certificate array. -/
def page19968 : RepresentativePage block root flagsPresent where
  representatives := Representatives19968.representativesPart
  coordinates := points19968
  checked := coordinatesOfList Representatives19968.representativesPart points19968 (by checked_rfl)
/-- The data at page 20000 of the chunked certificate array. -/
def page20000 : RepresentativePage block root flagsPresent where
  representatives := Representatives20000.representativesPart
  coordinates := points20000
  checked := coordinatesOfList Representatives20000.representativesPart points20000 (by checked_rfl)
/-- The data at page 20032 of the chunked certificate array. -/
def page20032 : RepresentativePage block root flagsPresent where
  representatives := Representatives20032.representativesPart
  coordinates := points20032
  checked := coordinatesOfList Representatives20032.representativesPart points20032 (by checked_rfl)
/-- The data at page 20064 of the chunked certificate array. -/
def page20064 : RepresentativePage block root flagsPresent where
  representatives := Representatives20064.representativesPart
  coordinates := points20064
  checked := coordinatesOfList Representatives20064.representativesPart points20064 (by checked_rfl)
/-- The data at page 20096 of the chunked certificate array. -/
def page20096 : RepresentativePage block root flagsPresent where
  representatives := Representatives20096.representativesPart
  coordinates := points20096
  checked := coordinatesOfList Representatives20096.representativesPart points20096 (by checked_rfl)
/-- The data at page 20128 of the chunked certificate array. -/
def page20128 : RepresentativePage block root flagsPresent where
  representatives := Representatives20128.representativesPart
  coordinates := points20128
  checked := coordinatesOfList Representatives20128.representativesPart points20128 (by checked_rfl)
/-- The data at page 20160 of the chunked certificate array. -/
def page20160 : RepresentativePage block root flagsPresent where
  representatives := Representatives20160.representativesPart
  coordinates := points20160
  checked := coordinatesOfList Representatives20160.representativesPart points20160 (by checked_rfl)
/-- The data at page 20192 of the chunked certificate array. -/
def page20192 : RepresentativePage block root flagsPresent where
  representatives := Representatives20192.representativesPart
  coordinates := points20192
  checked := coordinatesOfList Representatives20192.representativesPart points20192 (by checked_rfl)
/-- The data at page 20224 of the chunked certificate array. -/
def page20224 : RepresentativePage block root flagsPresent where
  representatives := Representatives20224.representativesPart
  coordinates := points20224
  checked := coordinatesOfList Representatives20224.representativesPart points20224 (by checked_rfl)
/-- The data at page 20256 of the chunked certificate array. -/
def page20256 : RepresentativePage block root flagsPresent where
  representatives := Representatives20256.representativesPart
  coordinates := points20256
  checked := coordinatesOfList Representatives20256.representativesPart points20256 (by checked_rfl)
/-- The data at page 20288 of the chunked certificate array. -/
def page20288 : RepresentativePage block root flagsPresent where
  representatives := Representatives20288.representativesPart
  coordinates := points20288
  checked := coordinatesOfList Representatives20288.representativesPart points20288 (by checked_rfl)
/-- The data at page 20320 of the chunked certificate array. -/
def page20320 : RepresentativePage block root flagsPresent where
  representatives := Representatives20320.representativesPart
  coordinates := points20320
  checked := coordinatesOfList Representatives20320.representativesPart points20320 (by checked_rfl)
/-- The data at page 20352 of the chunked certificate array. -/
def page20352 : RepresentativePage block root flagsPresent where
  representatives := Representatives20352.representativesPart
  coordinates := points20352
  checked := coordinatesOfList Representatives20352.representativesPart points20352 (by checked_rfl)
/-- The data at page 20384 of the chunked certificate array. -/
def page20384 : RepresentativePage block root flagsPresent where
  representatives := Representatives20384.representativesPart
  coordinates := points20384
  checked := coordinatesOfList Representatives20384.representativesPart points20384 (by checked_rfl)
/-- The data at page 20416 of the chunked certificate array. -/
def page20416 : RepresentativePage block root flagsPresent where
  representatives := Representatives20416.representativesPart
  coordinates := points20416
  checked := coordinatesOfList Representatives20416.representativesPart points20416 (by checked_rfl)
/-- The data at page 20448 of the chunked certificate array. -/
def page20448 : RepresentativePage block root flagsPresent where
  representatives := Representatives20448.representativesPart
  coordinates := points20448
  checked := coordinatesOfList Representatives20448.representativesPart points20448 (by checked_rfl)

/-- The checked representative pages from 18432 to 20448, in row order. -/
def pagesFrom18432 : Array (RepresentativePage block root flagsPresent) :=
  #[page18432, page18464, page18496, page18528, page18560, page18592, page18624, page18656,
    page18688, page18720, page18752, page18784, page18816, page18848, page18880, page18912,
    page18944, page18976, page19008, page19040, page19072, page19104, page19136, page19168,
    page19200, page19232, page19264, page19296, page19328, page19360, page19392, page19424,
    page19456, page19488, page19520, page19552, page19584, page19616, page19648, page19680,
    page19712, page19744, page19776, page19808, page19840, page19872, page19904, page19936,
    page19968, page20000, page20032, page20064, page20096, page20128, page20160, page20192,
    page20224, page20256, page20288, page20320, page20352, page20384, page20416, page20448]

/-- The numerical coordinates from pages 18432 to 20448, in the same order. -/
def numericFrom18432 : Array (Array (ℕ × ℕ)) :=
  #[points18432, points18464, points18496, points18528, points18560, points18592, points18624,
    points18656, points18688, points18720, points18752, points18784, points18816, points18848,
    points18880, points18912, points18944, points18976, points19008, points19040, points19072,
    points19104, points19136, points19168, points19200, points19232, points19264, points19296,
    points19328, points19360, points19392, points19424, points19456, points19488, points19520,
    points19552, points19584, points19616, points19648, points19680, points19712, points19744,
    points19776, points19808, points19840, points19872, points19904, points19936, points19968,
    points20000, points20032, points20064, points20096, points20128, points20160, points20192,
    points20224, points20256, points20288, points20320, points20352, points20384, points20416,
    points20448]

theorem coordinatesFrom18432 :
    pagesFrom18432.map (fun page => page.coordinates) = numericFrom18432 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block339

end
