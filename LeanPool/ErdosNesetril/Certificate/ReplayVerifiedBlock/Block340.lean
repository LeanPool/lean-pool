/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock340.B0000
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block340.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericPackedRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan338345
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherGluing
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitPairRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block340Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock

/-! Check gluing witnesses and assemble the verified table for block 340. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block340.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block340.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block340



open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The checked flag-pair orbit representatives in routing order. -/
def representatives : Array (Representative block root flagsPresent) :=
  (#[Representatives0000.representativesPart, Representatives0032.representativesPart,
    Representatives0064.representativesPart, Representatives0096.representativesPart,
    Representatives0128.representativesPart, Representatives0160.representativesPart,
    Representatives0192.representativesPart, Representatives0224.representativesPart,
    Representatives0256.representativesPart, Representatives0288.representativesPart,
    Representatives0320.representativesPart, Representatives0352.representativesPart,
    Representatives0384.representativesPart, Representatives0416.representativesPart,
    Representatives0448.representativesPart, Representatives0480.representativesPart,
    Representatives0512.representativesPart, Representatives0544.representativesPart,
    Representatives0576.representativesPart, Representatives0608.representativesPart,
    Representatives0640.representativesPart, Representatives0672.representativesPart,
    Representatives0704.representativesPart, Representatives0736.representativesPart,
    Representatives0768.representativesPart, Representatives0800.representativesPart,
    Representatives0832.representativesPart, Representatives0864.representativesPart,
    Representatives0896.representativesPart, Representatives0928.representativesPart,
    Representatives0960.representativesPart, Representatives0992.representativesPart,
    Representatives1024.representativesPart, Representatives1056.representativesPart,
    Representatives1088.representativesPart, Representatives1120.representativesPart,
    Representatives1152.representativesPart, Representatives1184.representativesPart,
    Representatives1216.representativesPart, Representatives1248.representativesPart,
    Representatives1280.representativesPart, Representatives1312.representativesPart,
    Representatives1344.representativesPart, Representatives1376.representativesPart,
    Representatives1408.representativesPart, Representatives1440.representativesPart,
    Representatives1472.representativesPart, Representatives1504.representativesPart,
    Representatives1536.representativesPart, Representatives1568.representativesPart,
    Representatives1600.representativesPart, Representatives1632.representativesPart,
    Representatives1664.representativesPart, Representatives1696.representativesPart,
    Representatives1728.representativesPart, Representatives1760.representativesPart,
    Representatives1792.representativesPart, Representatives1824.representativesPart,
    Representatives1856.representativesPart, Representatives1888.representativesPart,
    Representatives1920.representativesPart, Representatives1952.representativesPart,
    Representatives1984.representativesPart, Representatives2016.representativesPart,
    Representatives2048.representativesPart, Representatives2080.representativesPart,
    Representatives2112.representativesPart, Representatives2144.representativesPart,
    Representatives2176.representativesPart, Representatives2208.representativesPart,
    Representatives2240.representativesPart, Representatives2272.representativesPart,
    Representatives2304.representativesPart, Representatives2336.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block340
end
end

/- EN.Certificate.ReplayFlagActions.Block340.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block340



open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction


theorem coordinatesOfList (r : Array (Representative block root flagsPresent))
    (p : Array (ℕ × ℕ)) (h : p.toList = r.toList.map Representative.coordinates) :
    p = r.map Representative.coordinates := by
  exact Array.toList_inj.mp (by rw [Array.toList_map]; exact h)

/-- The data at page 0000 of the chunked certificate array. -/
def page0000 : RepresentativePage block root flagsPresent where
  representatives := Representatives0000.representativesPart
  coordinates := points0000
  checked := coordinatesOfList Representatives0000.representativesPart points0000 (by checked_rfl)
/-- The data at page 0032 of the chunked certificate array. -/
def page0032 : RepresentativePage block root flagsPresent where
  representatives := Representatives0032.representativesPart
  coordinates := points0032
  checked := coordinatesOfList Representatives0032.representativesPart points0032 (by checked_rfl)
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := points0064
  checked := coordinatesOfList Representatives0064.representativesPart points0064 (by checked_rfl)
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := points0096
  checked := coordinatesOfList Representatives0096.representativesPart points0096 (by checked_rfl)
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := points0128
  checked := coordinatesOfList Representatives0128.representativesPart points0128 (by checked_rfl)
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := points0160
  checked := coordinatesOfList Representatives0160.representativesPart points0160 (by checked_rfl)
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := Representatives0192.representativesPart
  coordinates := points0192
  checked := coordinatesOfList Representatives0192.representativesPart points0192 (by checked_rfl)
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := Representatives0224.representativesPart
  coordinates := points0224
  checked := coordinatesOfList Representatives0224.representativesPart points0224 (by checked_rfl)
/-- The data at page 0256 of the chunked certificate array. -/
def page0256 : RepresentativePage block root flagsPresent where
  representatives := Representatives0256.representativesPart
  coordinates := points0256
  checked := coordinatesOfList Representatives0256.representativesPart points0256 (by checked_rfl)
/-- The data at page 0288 of the chunked certificate array. -/
def page0288 : RepresentativePage block root flagsPresent where
  representatives := Representatives0288.representativesPart
  coordinates := points0288
  checked := coordinatesOfList Representatives0288.representativesPart points0288 (by checked_rfl)
/-- The data at page 0320 of the chunked certificate array. -/
def page0320 : RepresentativePage block root flagsPresent where
  representatives := Representatives0320.representativesPart
  coordinates := points0320
  checked := coordinatesOfList Representatives0320.representativesPart points0320 (by checked_rfl)
/-- The data at page 0352 of the chunked certificate array. -/
def page0352 : RepresentativePage block root flagsPresent where
  representatives := Representatives0352.representativesPart
  coordinates := points0352
  checked := coordinatesOfList Representatives0352.representativesPart points0352 (by checked_rfl)
/-- The data at page 0384 of the chunked certificate array. -/
def page0384 : RepresentativePage block root flagsPresent where
  representatives := Representatives0384.representativesPart
  coordinates := points0384
  checked := coordinatesOfList Representatives0384.representativesPart points0384 (by checked_rfl)
/-- The data at page 0416 of the chunked certificate array. -/
def page0416 : RepresentativePage block root flagsPresent where
  representatives := Representatives0416.representativesPart
  coordinates := points0416
  checked := coordinatesOfList Representatives0416.representativesPart points0416 (by checked_rfl)
/-- The data at page 0448 of the chunked certificate array. -/
def page0448 : RepresentativePage block root flagsPresent where
  representatives := Representatives0448.representativesPart
  coordinates := points0448
  checked := coordinatesOfList Representatives0448.representativesPart points0448 (by checked_rfl)
/-- The data at page 0480 of the chunked certificate array. -/
def page0480 : RepresentativePage block root flagsPresent where
  representatives := Representatives0480.representativesPart
  coordinates := points0480
  checked := coordinatesOfList Representatives0480.representativesPart points0480 (by checked_rfl)
/-- The data at page 0512 of the chunked certificate array. -/
def page0512 : RepresentativePage block root flagsPresent where
  representatives := Representatives0512.representativesPart
  coordinates := points0512
  checked := coordinatesOfList Representatives0512.representativesPart points0512 (by checked_rfl)
/-- The data at page 0544 of the chunked certificate array. -/
def page0544 : RepresentativePage block root flagsPresent where
  representatives := Representatives0544.representativesPart
  coordinates := points0544
  checked := coordinatesOfList Representatives0544.representativesPart points0544 (by checked_rfl)
/-- The data at page 0576 of the chunked certificate array. -/
def page0576 : RepresentativePage block root flagsPresent where
  representatives := Representatives0576.representativesPart
  coordinates := points0576
  checked := coordinatesOfList Representatives0576.representativesPart points0576 (by checked_rfl)
/-- The data at page 0608 of the chunked certificate array. -/
def page0608 : RepresentativePage block root flagsPresent where
  representatives := Representatives0608.representativesPart
  coordinates := points0608
  checked := coordinatesOfList Representatives0608.representativesPart points0608 (by checked_rfl)
/-- The data at page 0640 of the chunked certificate array. -/
def page0640 : RepresentativePage block root flagsPresent where
  representatives := Representatives0640.representativesPart
  coordinates := points0640
  checked := coordinatesOfList Representatives0640.representativesPart points0640 (by checked_rfl)
/-- The data at page 0672 of the chunked certificate array. -/
def page0672 : RepresentativePage block root flagsPresent where
  representatives := Representatives0672.representativesPart
  coordinates := points0672
  checked := coordinatesOfList Representatives0672.representativesPart points0672 (by checked_rfl)
/-- The data at page 0704 of the chunked certificate array. -/
def page0704 : RepresentativePage block root flagsPresent where
  representatives := Representatives0704.representativesPart
  coordinates := points0704
  checked := coordinatesOfList Representatives0704.representativesPart points0704 (by checked_rfl)
/-- The data at page 0736 of the chunked certificate array. -/
def page0736 : RepresentativePage block root flagsPresent where
  representatives := Representatives0736.representativesPart
  coordinates := points0736
  checked := coordinatesOfList Representatives0736.representativesPart points0736 (by checked_rfl)
/-- The data at page 0768 of the chunked certificate array. -/
def page0768 : RepresentativePage block root flagsPresent where
  representatives := Representatives0768.representativesPart
  coordinates := points0768
  checked := coordinatesOfList Representatives0768.representativesPart points0768 (by checked_rfl)
/-- The data at page 0800 of the chunked certificate array. -/
def page0800 : RepresentativePage block root flagsPresent where
  representatives := Representatives0800.representativesPart
  coordinates := points0800
  checked := coordinatesOfList Representatives0800.representativesPart points0800 (by checked_rfl)
/-- The data at page 0832 of the chunked certificate array. -/
def page0832 : RepresentativePage block root flagsPresent where
  representatives := Representatives0832.representativesPart
  coordinates := points0832
  checked := coordinatesOfList Representatives0832.representativesPart points0832 (by checked_rfl)
/-- The data at page 0864 of the chunked certificate array. -/
def page0864 : RepresentativePage block root flagsPresent where
  representatives := Representatives0864.representativesPart
  coordinates := points0864
  checked := coordinatesOfList Representatives0864.representativesPart points0864 (by checked_rfl)
/-- The data at page 0896 of the chunked certificate array. -/
def page0896 : RepresentativePage block root flagsPresent where
  representatives := Representatives0896.representativesPart
  coordinates := points0896
  checked := coordinatesOfList Representatives0896.representativesPart points0896 (by checked_rfl)
/-- The data at page 0928 of the chunked certificate array. -/
def page0928 : RepresentativePage block root flagsPresent where
  representatives := Representatives0928.representativesPart
  coordinates := points0928
  checked := coordinatesOfList Representatives0928.representativesPart points0928 (by checked_rfl)
/-- The data at page 0960 of the chunked certificate array. -/
def page0960 : RepresentativePage block root flagsPresent where
  representatives := Representatives0960.representativesPart
  coordinates := points0960
  checked := coordinatesOfList Representatives0960.representativesPart points0960 (by checked_rfl)
/-- The data at page 0992 of the chunked certificate array. -/
def page0992 : RepresentativePage block root flagsPresent where
  representatives := Representatives0992.representativesPart
  coordinates := points0992
  checked := coordinatesOfList Representatives0992.representativesPart points0992 (by checked_rfl)
/-- The data at page 1024 of the chunked certificate array. -/
def page1024 : RepresentativePage block root flagsPresent where
  representatives := Representatives1024.representativesPart
  coordinates := points1024
  checked := coordinatesOfList Representatives1024.representativesPart points1024 (by checked_rfl)
/-- The data at page 1056 of the chunked certificate array. -/
def page1056 : RepresentativePage block root flagsPresent where
  representatives := Representatives1056.representativesPart
  coordinates := points1056
  checked := coordinatesOfList Representatives1056.representativesPart points1056 (by checked_rfl)
/-- The data at page 1088 of the chunked certificate array. -/
def page1088 : RepresentativePage block root flagsPresent where
  representatives := Representatives1088.representativesPart
  coordinates := points1088
  checked := coordinatesOfList Representatives1088.representativesPart points1088 (by checked_rfl)
/-- The data at page 1120 of the chunked certificate array. -/
def page1120 : RepresentativePage block root flagsPresent where
  representatives := Representatives1120.representativesPart
  coordinates := points1120
  checked := coordinatesOfList Representatives1120.representativesPart points1120 (by checked_rfl)
/-- The data at page 1152 of the chunked certificate array. -/
def page1152 : RepresentativePage block root flagsPresent where
  representatives := Representatives1152.representativesPart
  coordinates := points1152
  checked := coordinatesOfList Representatives1152.representativesPart points1152 (by checked_rfl)
/-- The data at page 1184 of the chunked certificate array. -/
def page1184 : RepresentativePage block root flagsPresent where
  representatives := Representatives1184.representativesPart
  coordinates := points1184
  checked := coordinatesOfList Representatives1184.representativesPart points1184 (by checked_rfl)
/-- The data at page 1216 of the chunked certificate array. -/
def page1216 : RepresentativePage block root flagsPresent where
  representatives := Representatives1216.representativesPart
  coordinates := points1216
  checked := coordinatesOfList Representatives1216.representativesPart points1216 (by checked_rfl)
/-- The data at page 1248 of the chunked certificate array. -/
def page1248 : RepresentativePage block root flagsPresent where
  representatives := Representatives1248.representativesPart
  coordinates := points1248
  checked := coordinatesOfList Representatives1248.representativesPart points1248 (by checked_rfl)
/-- The data at page 1280 of the chunked certificate array. -/
def page1280 : RepresentativePage block root flagsPresent where
  representatives := Representatives1280.representativesPart
  coordinates := points1280
  checked := coordinatesOfList Representatives1280.representativesPart points1280 (by checked_rfl)
/-- The data at page 1312 of the chunked certificate array. -/
def page1312 : RepresentativePage block root flagsPresent where
  representatives := Representatives1312.representativesPart
  coordinates := points1312
  checked := coordinatesOfList Representatives1312.representativesPart points1312 (by checked_rfl)
/-- The data at page 1344 of the chunked certificate array. -/
def page1344 : RepresentativePage block root flagsPresent where
  representatives := Representatives1344.representativesPart
  coordinates := points1344
  checked := coordinatesOfList Representatives1344.representativesPart points1344 (by checked_rfl)
/-- The data at page 1376 of the chunked certificate array. -/
def page1376 : RepresentativePage block root flagsPresent where
  representatives := Representatives1376.representativesPart
  coordinates := points1376
  checked := coordinatesOfList Representatives1376.representativesPart points1376 (by checked_rfl)
/-- The data at page 1408 of the chunked certificate array. -/
def page1408 : RepresentativePage block root flagsPresent where
  representatives := Representatives1408.representativesPart
  coordinates := points1408
  checked := coordinatesOfList Representatives1408.representativesPart points1408 (by checked_rfl)
/-- The data at page 1440 of the chunked certificate array. -/
def page1440 : RepresentativePage block root flagsPresent where
  representatives := Representatives1440.representativesPart
  coordinates := points1440
  checked := coordinatesOfList Representatives1440.representativesPart points1440 (by checked_rfl)
/-- The data at page 1472 of the chunked certificate array. -/
def page1472 : RepresentativePage block root flagsPresent where
  representatives := Representatives1472.representativesPart
  coordinates := points1472
  checked := coordinatesOfList Representatives1472.representativesPart points1472 (by checked_rfl)
/-- The data at page 1504 of the chunked certificate array. -/
def page1504 : RepresentativePage block root flagsPresent where
  representatives := Representatives1504.representativesPart
  coordinates := points1504
  checked := coordinatesOfList Representatives1504.representativesPart points1504 (by checked_rfl)
/-- The data at page 1536 of the chunked certificate array. -/
def page1536 : RepresentativePage block root flagsPresent where
  representatives := Representatives1536.representativesPart
  coordinates := points1536
  checked := coordinatesOfList Representatives1536.representativesPart points1536 (by checked_rfl)
/-- The data at page 1568 of the chunked certificate array. -/
def page1568 : RepresentativePage block root flagsPresent where
  representatives := Representatives1568.representativesPart
  coordinates := points1568
  checked := coordinatesOfList Representatives1568.representativesPart points1568 (by checked_rfl)
/-- The data at page 1600 of the chunked certificate array. -/
def page1600 : RepresentativePage block root flagsPresent where
  representatives := Representatives1600.representativesPart
  coordinates := points1600
  checked := coordinatesOfList Representatives1600.representativesPart points1600 (by checked_rfl)
/-- The data at page 1632 of the chunked certificate array. -/
def page1632 : RepresentativePage block root flagsPresent where
  representatives := Representatives1632.representativesPart
  coordinates := points1632
  checked := coordinatesOfList Representatives1632.representativesPart points1632 (by checked_rfl)
/-- The data at page 1664 of the chunked certificate array. -/
def page1664 : RepresentativePage block root flagsPresent where
  representatives := Representatives1664.representativesPart
  coordinates := points1664
  checked := coordinatesOfList Representatives1664.representativesPart points1664 (by checked_rfl)
/-- The data at page 1696 of the chunked certificate array. -/
def page1696 : RepresentativePage block root flagsPresent where
  representatives := Representatives1696.representativesPart
  coordinates := points1696
  checked := coordinatesOfList Representatives1696.representativesPart points1696 (by checked_rfl)
/-- The data at page 1728 of the chunked certificate array. -/
def page1728 : RepresentativePage block root flagsPresent where
  representatives := Representatives1728.representativesPart
  coordinates := points1728
  checked := coordinatesOfList Representatives1728.representativesPart points1728 (by checked_rfl)
/-- The data at page 1760 of the chunked certificate array. -/
def page1760 : RepresentativePage block root flagsPresent where
  representatives := Representatives1760.representativesPart
  coordinates := points1760
  checked := coordinatesOfList Representatives1760.representativesPart points1760 (by checked_rfl)
/-- The data at page 1792 of the chunked certificate array. -/
def page1792 : RepresentativePage block root flagsPresent where
  representatives := Representatives1792.representativesPart
  coordinates := points1792
  checked := coordinatesOfList Representatives1792.representativesPart points1792 (by checked_rfl)
/-- The data at page 1824 of the chunked certificate array. -/
def page1824 : RepresentativePage block root flagsPresent where
  representatives := Representatives1824.representativesPart
  coordinates := points1824
  checked := coordinatesOfList Representatives1824.representativesPart points1824 (by checked_rfl)
/-- The data at page 1856 of the chunked certificate array. -/
def page1856 : RepresentativePage block root flagsPresent where
  representatives := Representatives1856.representativesPart
  coordinates := points1856
  checked := coordinatesOfList Representatives1856.representativesPart points1856 (by checked_rfl)
/-- The data at page 1888 of the chunked certificate array. -/
def page1888 : RepresentativePage block root flagsPresent where
  representatives := Representatives1888.representativesPart
  coordinates := points1888
  checked := coordinatesOfList Representatives1888.representativesPart points1888 (by checked_rfl)
/-- The data at page 1920 of the chunked certificate array. -/
def page1920 : RepresentativePage block root flagsPresent where
  representatives := Representatives1920.representativesPart
  coordinates := points1920
  checked := coordinatesOfList Representatives1920.representativesPart points1920 (by checked_rfl)
/-- The data at page 1952 of the chunked certificate array. -/
def page1952 : RepresentativePage block root flagsPresent where
  representatives := Representatives1952.representativesPart
  coordinates := points1952
  checked := coordinatesOfList Representatives1952.representativesPart points1952 (by checked_rfl)
/-- The data at page 1984 of the chunked certificate array. -/
def page1984 : RepresentativePage block root flagsPresent where
  representatives := Representatives1984.representativesPart
  coordinates := points1984
  checked := coordinatesOfList Representatives1984.representativesPart points1984 (by checked_rfl)
/-- The data at page 2016 of the chunked certificate array. -/
def page2016 : RepresentativePage block root flagsPresent where
  representatives := Representatives2016.representativesPart
  coordinates := points2016
  checked := coordinatesOfList Representatives2016.representativesPart points2016 (by checked_rfl)
/-- The data at page 2048 of the chunked certificate array. -/
def page2048 : RepresentativePage block root flagsPresent where
  representatives := Representatives2048.representativesPart
  coordinates := points2048
  checked := coordinatesOfList Representatives2048.representativesPart points2048 (by checked_rfl)
/-- The data at page 2080 of the chunked certificate array. -/
def page2080 : RepresentativePage block root flagsPresent where
  representatives := Representatives2080.representativesPart
  coordinates := points2080
  checked := coordinatesOfList Representatives2080.representativesPart points2080 (by checked_rfl)
/-- The data at page 2112 of the chunked certificate array. -/
def page2112 : RepresentativePage block root flagsPresent where
  representatives := Representatives2112.representativesPart
  coordinates := points2112
  checked := coordinatesOfList Representatives2112.representativesPart points2112 (by checked_rfl)
/-- The data at page 2144 of the chunked certificate array. -/
def page2144 : RepresentativePage block root flagsPresent where
  representatives := Representatives2144.representativesPart
  coordinates := points2144
  checked := coordinatesOfList Representatives2144.representativesPart points2144 (by checked_rfl)
/-- The data at page 2176 of the chunked certificate array. -/
def page2176 : RepresentativePage block root flagsPresent where
  representatives := Representatives2176.representativesPart
  coordinates := points2176
  checked := coordinatesOfList Representatives2176.representativesPart points2176 (by checked_rfl)
/-- The data at page 2208 of the chunked certificate array. -/
def page2208 : RepresentativePage block root flagsPresent where
  representatives := Representatives2208.representativesPart
  coordinates := points2208
  checked := coordinatesOfList Representatives2208.representativesPart points2208 (by checked_rfl)
/-- The data at page 2240 of the chunked certificate array. -/
def page2240 : RepresentativePage block root flagsPresent where
  representatives := Representatives2240.representativesPart
  coordinates := points2240
  checked := coordinatesOfList Representatives2240.representativesPart points2240 (by checked_rfl)
/-- The data at page 2272 of the chunked certificate array. -/
def page2272 : RepresentativePage block root flagsPresent where
  representatives := Representatives2272.representativesPart
  coordinates := points2272
  checked := coordinatesOfList Representatives2272.representativesPart points2272 (by checked_rfl)
/-- The data at page 2304 of the chunked certificate array. -/
def page2304 : RepresentativePage block root flagsPresent where
  representatives := Representatives2304.representativesPart
  coordinates := points2304
  checked := coordinatesOfList Representatives2304.representativesPart points2304 (by checked_rfl)
/-- The data at page 2336 of the chunked certificate array. -/
def page2336 : RepresentativePage block root flagsPresent where
  representatives := Representatives2336.representativesPart
  coordinates := points2336
  checked := coordinatesOfList Representatives2336.representativesPart points2336 (by checked_rfl)

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160, page0192, page0224, page0256,
    page0288, page0320, page0352, page0384, page0416, page0448, page0480, page0512, page0544,
    page0576, page0608, page0640, page0672, page0704, page0736, page0768, page0800, page0832,
    page0864, page0896, page0928, page0960, page0992, page1024, page1056, page1088, page1120,
    page1152, page1184, page1216, page1248, page1280, page1312, page1344, page1376, page1408,
    page1440, page1472, page1504, page1536, page1568, page1600, page1632, page1664, page1696,
    page1728, page1760, page1792, page1824, page1856, page1888, page1920, page1952, page1984,
    page2016, page2048, page2080, page2112, page2144, page2176, page2208, page2240, page2272,
    page2304, page2336]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := by
  checked_rfl


theorem numericPages_eq : numericPages = representativePages.map (fun page => page.coordinates)
    := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block340
end
end
end

/- EN.Certificate.ReplayFlagActions.Block340.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block340.PackedCoordinates -/
section
namespace EN.Certificate.ReplayFlagActions.Block340



open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "194306865726297551591720014752063831561980787133653452675858954353656\
    0643570346663260696231171807877702193071266223814752884226284228530038805833746964336530\
    6292963552174677645680963436480588232317094144227233896814224958749604043996716641462820\
    1520689278151519352938479325361306862484336392923051247481463043741837689797696003050845\
    627208541914571468089202900634013374026098934273")
    ,
    (certificateNumeral% "195547569070949509723419295751030218181747020359147877609545160782491\
    8934137410576372664552261792716706173251795595923919900997910646819123955178272062757640\
    4133549736252535861660908025953338043606257591548096573326843090875036553057398407756501\
    4056959298591645005878503366402425645184063480279608512547952989508389137765499835565887\
    998619520552674437719117667457568786593769128448")]

theorem packedPart0 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 158 (0 : Fin ((158 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (0 : Fin ((158 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (0 : Fin ((158 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart1 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 158 (1 : Fin ((158 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (1 : Fin ((158 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (1 : Fin ((158 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart2 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 158 (2 : Fin ((158 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (2 : Fin ((158 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (2 : Fin ((158 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart3 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 158 (3 : Fin ((158 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (3 : Fin ((158 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (3 : Fin ((158 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart4 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 158 (4 : Fin ((158 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (4 : Fin ((158 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (4 : Fin ((158 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart5 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 158 (5 : Fin ((158 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (5 : Fin ((158 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (5 : Fin ((158 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart6 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 158 (6 : Fin ((158 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (6 : Fin ((158 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (6 : Fin ((158 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart7 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 158 (7 : Fin ((158 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (7 : Fin ((158 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (7 : Fin ((158 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart8 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 158 (8 : Fin ((158 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (8 : Fin ((158 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (8 : Fin ((158 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart9 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 158 (9 : Fin ((158 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (9 : Fin ((158 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (9 : Fin ((158 + 15) / 16)) i).val]! := by decide +kernel

theorem packedImages_eq (g : Fin 2) : ∀ i : Fin 158,
    packedImage 8 (packedImages g) i.val = (imageTable g)[i.val]! := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact packedPart0 g
  · exact packedPart1 g
  · exact packedPart2 g
  · exact packedPart3 g
  · exact packedPart4 g
  · exact packedPart5 g
  · exact packedPart6 g
  · exact packedPart7 g
  · exact packedPart8 g
  · exact packedPart9 g

end EN.Certificate.ReplayFlagActions.Block340
end

/- EN.Certificate.ReplayFlagActions.Block340.Routes000 -/
section
namespace EN.Certificate.ReplayFlagActions.Block340


/-- Decode a coordinate page without stepping over each earlier page. -/
def coordinatePage (q : ℕ) : Array (ℕ × ℕ) :=
  (if q < 37 then (if q < 18 then (if q < 9 then (if q < 4 then (if q < 2 then (if q < 1 then
    points0000 else points0032) else (if q < 3 then points0064 else points0096)) else (if q < 6
    then (if q < 5 then points0128 else points0160) else (if q < 7 then points0192 else (if q <
    8 then points0224 else points0256)))) else (if q < 13 then (if q < 11 then (if q < 10 then
    points0288 else points0320) else (if q < 12 then points0352 else points0384)) else (if q <
    15 then (if q < 14 then points0416 else points0448) else (if q < 16 then points0480 else (if
    q < 17 then points0512 else points0544))))) else (if q < 27 then (if q < 22 then (if q < 20
    then (if q < 19 then points0576 else points0608) else (if q < 21 then points0640 else
    points0672)) else (if q < 24 then (if q < 23 then points0704 else points0736) else (if q <
    25 then points0768 else (if q < 26 then points0800 else points0832)))) else (if q < 32 then
    (if q < 29 then (if q < 28 then points0864 else points0896) else (if q < 30 then points0928
    else (if q < 31 then points0960 else points0992))) else (if q < 34 then (if q < 33 then
    points1024 else points1056) else (if q < 35 then points1088 else (if q < 36 then points1120
    else points1152)))))) else (if q < 55 then (if q < 46 then (if q < 41 then (if q < 39 then
    (if q < 38 then points1184 else points1216) else (if q < 40 then points1248 else
    points1280)) else (if q < 43 then (if q < 42 then points1312 else points1344) else (if q <
    44 then points1376 else (if q < 45 then points1408 else points1440)))) else (if q < 50 then
    (if q < 48 then (if q < 47 then points1472 else points1504) else (if q < 49 then points1536
    else points1568)) else (if q < 52 then (if q < 51 then points1600 else points1632) else (if
    q < 53 then points1664 else (if q < 54 then points1696 else points1728))))) else (if q < 64
    then (if q < 59 then (if q < 57 then (if q < 56 then points1760 else points1792) else (if q
    < 58 then points1824 else points1856)) else (if q < 61 then (if q < 60 then points1888 else
    points1920) else (if q < 62 then points1952 else (if q < 63 then points1984 else
    points2016)))) else (if q < 69 then (if q < 66 then (if q < 65 then points2048 else
    points2080) else (if q < 67 then points2112 else (if q < 68 then points2144 else
    points2176))) else (if q < 71 then (if q < 70 then points2208 else points2240) else (if q <
    72 then points2272 else (if q < 73 then points2304 else points2336)))))))

theorem coordinatePage_table : (List.range 74).map coordinatePage = numericPages.toList := by
  checked_rfl

/-- Look up the array of representative coordinates for a given page. -/
def coordinateLookup (q : ℕ) : Option (Array (ℕ × ℕ)) :=
  if q < 74 then some (coordinatePage q) else none

theorem coordinateLookup_eq (q : ℕ) : numericPages[q]? = coordinateLookup q := by
  have h := congrArg (fun xs => xs[q]?) coordinatePage_table
  simp only [List.getElem?_map, Array.getElem?_toList] at h
  unfold coordinateLookup
  by_cases hi : q < 74
  · rw [List.getElem?_range hi] at h
    exact h.symm.trans (by rw [ite_eq_left hi]; rfl)
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)] at h
    exact h.symm.trans (by rw [ite_eq_right hi]; rfl)

end EN.Certificate.ReplayFlagActions.Block340

section
section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;1:0;2:;2:1;3:;4:;5:;6:;7:;6:1;7:1;8:\
    \x3b9:;10:;9:1;10:1;11:;12:;13:;14:;15:;16:;15:1;16:1;17:;18:;17:1;18:1;19:;20:;21:;22:;23\
    :;23:1;24:;25:;25:1;26:;27:;28:;29:;30:;31:;32:;33:;34:;35:;36:;37:;38:;39:;40:;41:;42:;43\
    :;44:;45:;46:;47:;48:;49:;50:;51:;52:;53:;54:;55:;56:;57:;58:;59:;60:;61:;62:;63:;64:;65:;\
    28:1;29:1;32:1;33:1;30:1;31:1;36:1;37:1;34:1;35:1;38:1;39:1;40:1;41:1;43:1;42:1;44:1;46:1;\
    45:1;47:1;48:1;49:1;51:1;50:1;53:1;52:1;54:1;55:1;56:1;57:1;59:1;58:1;60:1;62:1;61:1;63:1;\
    64:1;65:1;66:;67:;67:1;68:;68:1;69:;70:;70:1;71:;72:;72:1;73:;74:;74:1;75:;76:;76:1;77:;78\
    :;78:1;79:;79:1;80:;81:;82:;82:1;83:;84:;84:1;85:;86:;86:1;87:;88:;89:;89:1;90:;91:;91:1;9\
    2:;92:1;93:"
/-- The recorded number of reversed routes for row 000. -/
def RouteRow000Reversals : ℕ := 4

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 158) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow000Reversals j.val == 1)
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 158, RouteRow000Check j :=
  Scan338345.checkRow (w := 158) RouteRow000 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow000Reversals j == 1)
    (0, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 003. -/
def RouteRow003 : Array (Route 2) := doubleRoutes% "94:;95:;95:00;96:;97:;96:10;97:10;98:;99:;\
    100:;101:;102:;103:;104:;103:10;104:10;105:;106:;107:;108:;109:;110:;111:;112:;113:;114:;1\
    15:;116:;117:;118:;119:;120:;121:;122:;123:;124:;125:;107:10;108:10;105:10;106:10;109:10;1\
    10:10;111:10;112:10;116:10;117:10;113:10;114:10;115:10;119:10;118:10;120:10;121:10;122:10;\
    125:10;123:10;124:10;126:;126:10;127:;128:;129:;130:;129:10;130:10;131:;131:10;132:;133:;1\
    34:;135:;136:;135:10;136:10;137:;138:;137:10;138:10;139:;140:;141:;142:;143:;144:;143:10;1\
    44:10;145:;146:;146:10;147:;148:;149:;150:;150:10;151:;152:;153:;154:;155:;156:;157:;158:;\
    159:;160:;161:;162:;163:;164:;165:;166:;167:;168:;153:10;152:10;154:10;155:10;158:10;156:1\
    0;157:10;159:10;161:10;160:10;162:10;163:10;164:10;167:10;165:10;166:10;168:10;169:;169:10\
    \x3b170:;171:;172:;173:;172:10;173:10;174:;175:;175:10;176:;177:;178:;179:;180:;179:10;180\
    :10;181:;182:;182:10;183:;184:;185:;185:10"
/-- The recorded number of reversed routes for row 003. -/
def RouteRow003Reversals : ℕ := 4

/-- The route validity condition for a column of row 003. -/
abbrev RouteRow003Check (j : Fin 155) : Prop :=
  let route := (RouteRow003[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow003Reversals j.val == 1)
    (3, 3 + j.val) = true

theorem RouteRow003OK : ∀ j : Fin 155, RouteRow003Check j :=
  Scan338345.checkRow (w := 155) RouteRow003 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow003Reversals j == 1)
    (3, 3 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "186:;187:;188:;189:;188:0;189:1;190:;191:;\
    192:;191:1;192:1;193:;194:;195:;196:;197:;198:;197:1;198:1;199:;200:;199:1;200:1;201:;202:\
    \x3b203:;204:;205:;205:1;206:;207:;207:1;208:;209:;210:;211:;212:;213:;214:;215:;216:;217:\
    \x3b218:;219:;220:;221:;222:;223:;224:;225:;226:;227:;228:;229:;230:;231:;232:;233:;234:;2\
    35:;236:;237:;238:;239:;240:;241:;242:;243:;244:;245:;246:;247:;210:1;211:1;214:1;215:1;21\
    2:1;213:1;218:1;219:1;216:1;217:1;220:1;221:1;222:1;223:1;225:1;224:1;226:1;228:1;227:1;22\
    9:1;230:1;231:1;233:1;232:1;235:1;234:1;236:1;237:1;238:1;239:1;241:1;240:1;242:1;244:1;24\
    3:1;245:1;246:1;247:1;248:;249:;249:1;250:;250:1;251:;252:;252:1;253:;254:;254:1;255:;256:\
    \x3b256:1;257:;258:;258:1;259:;260:;260:1;261:;261:1;262:;263:;264:;264:1;265:;266:;266:1;\
    267:;268:;268:1;269:;270:;271:;271:1;272:;273:;273:1;274:;274:1;275:"
/-- The recorded number of reversed routes for row 006. -/
def RouteRow006Reversals : ℕ := 16

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 152) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow006Reversals j.val == 1)
    (6, 6 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 152, RouteRow006Check j :=
  Scan338345.checkRow (w := 152) RouteRow006 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow006Reversals j == 1)
    (6, 6 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "276:;189:10;277:;189:0;277:0;278:;279:;280\
    :;279:1;280:1;281:;282:;283:;284:;285:;286:;285:1;286:1;287:;288:;287:1;288:1;289:;290:;29\
    1:;292:;293:;293:1;294:;295:;295:1;296:;297:;298:;299:;300:;301:;302:;303:;304:;305:;306:;\
    307:;308:;309:;310:;311:;312:;313:;314:;315:;316:;317:;318:;319:;320:;321:;322:;323:;324:;\
    325:;326:;327:;328:;329:;330:;331:;332:;333:;334:;335:;298:1;299:1;302:1;303:1;300:1;301:1\
    \x3b306:1;307:1;304:1;305:1;308:1;309:1;310:1;311:1;313:1;312:1;314:1;316:1;315:1;317:1;31\
    8:1;319:1;321:1;320:1;323:1;322:1;324:1;325:1;326:1;327:1;329:1;328:1;330:1;332:1;331:1;33\
    3:1;334:1;335:1;336:;337:;337:1;338:;338:1;339:;340:;340:1;341:;342:;342:1;343:;344:;344:1\
    \x3b345:;346:;346:1;347:;348:;348:1;349:;349:1;350:;351:;352:;352:1;353:;354:;354:1;355:;3\
    56:;356:1;357:;358:;359:;359:1;360:;361:;361:1;362:;362:1;363:"
/-- The recorded number of reversed routes for row 007. -/
def RouteRow007Reversals : ℕ := 26

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 151) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow007Reversals j.val == 1)
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 151, RouteRow007Check j :=
  Scan338345.checkRow (w := 151) RouteRow007 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow007Reversals j == 1)
    (7, 7 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "364:;365:;366:;365:0;366:0;365:00;366:00;367:;\
    368:;369:;370:;369:1;370:1;371:;372:;371:1;372:1;373:;374:;375:;376:;377:;377:1;378:;379:;379:\
    1;380:;381:;369:10;370:10;367:00;368:00;369:00;370:00;371:10;372:10;374:00;375:00;371:00;372:0\
    0;373:00;377:10;376:00;377:00;378:00;379:10;381:00;379:00;380:00;382:;382:10;383:;384:;385:;38\
    6:;385:10;386:10;387:;387:10;388:;389:;390:;391:;392:;391:10;392:10;369:0;370:0;369:01;370:01;\
    367:0;368:0;374:0;375:0;371:0;372:0;371:01;372:01;373:0;377:0;377:01;376:0;378:0;381:0;379:0;3\
    79:01;380:0;382:1;383:0;382:0;385:1;384:0;386:1;385:0;386:0;387:1;388:0;387:0;389:0;391:1;390:\
    0;392:1;391:0;392:0;383:00;382:00;382:01;385:00;385:01;384:00;386:00;386:01;388:00;387:00;387:\
    01;389:00;391:00;391:01;390:00;392:00;392:01;393:;393:00;393:0;394:;394:0;395:;394:00;395:00;3\
    95:0;396:;396:00;396:0;397:;398:;398:0;399:;398:00;399:00;399:0;400:;400:00;400:0;401:;401:0;4\
    01:00"
/-- The recorded number of reversed routes for row 012. -/
def RouteRow012Reversals : ℕ := 0

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 146) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow012Reversals j.val == 1)
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 146, RouteRow012Check j :=
  Scan338345.checkRow (w := 146) RouteRow012 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow012Reversals j == 1)
    (12, 12 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "402:;403:;404:;405:;404:00;405:10;406:;407\
    :;408:;409:;410:;411:;412:;413:;414:;415:;416:;417:;418:;419:;420:;421:;422:;423:;424:;425\
    :;426:;408:10;409:10;406:10;407:10;410:10;411:10;412:10;413:10;417:10;418:10;414:10;415:10\
    \x3b416:10;420:10;419:10;421:10;422:10;423:10;426:10;424:10;425:10;427:;427:10;428:;429:;4\
    30:;431:;430:10;431:10;432:;432:10;433:;434:;435:;436:;437:;436:10;437:10;438:;439:;438:10\
    \x3b439:10;440:;441:;442:;443:;444:;445:;444:10;445:10;446:;447:;447:10;448:;449:;450:;451\
    :;451:10;452:;453:;454:;455:;456:;457:;458:;459:;460:;461:;462:;463:;464:;465:;466:;467:;4\
    68:;469:;454:10;453:10;455:10;456:10;459:10;457:10;458:10;460:10;462:10;461:10;463:10;464:\
    10;465:10;468:10;466:10;467:10;469:10;470:;470:10;471:;472:;473:;474:;473:10;474:10;475:;4\
    76:;476:10;477:;478:;479:;480:;481:;480:10;481:10;482:;483:;483:10;484:;485:;486:;486:10"
/-- The recorded number of reversed routes for row 013. -/
def RouteRow013Reversals : ℕ := 16

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 145) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow013Reversals j.val == 1)
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 145, RouteRow013Check j :=
  Scan338345.checkRow (w := 145) RouteRow013 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow013Reversals j == 1)
    (13, 13 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 2) := doubleRoutes% "487:;405:1;488:;405:00;488:00;489:;490:;49\
    1:;492:;493:;494:;495:;496:;497:;498:;499:;500:;501:;502:;503:;504:;505:;506:;507:;508:;50\
    9:;491:10;492:10;489:10;490:10;493:10;494:10;495:10;496:10;500:10;501:10;497:10;498:10;499\
    :10;503:10;502:10;504:10;505:10;506:10;509:10;507:10;508:10;510:;510:10;511:;512:;513:;514\
    :;513:10;514:10;515:;515:10;516:;517:;518:;519:;520:;519:10;520:10;521:;522:;521:10;522:10\
    \x3b523:;524:;525:;526:;527:;528:;527:10;528:10;529:;530:;530:10;531:;532:;533:;534:;534:1\
    0;535:;536:;537:;538:;539:;540:;541:;542:;543:;544:;545:;546:;547:;548:;549:;550:;551:;552\
    :;537:10;536:10;538:10;539:10;542:10;540:10;541:10;543:10;545:10;544:10;546:10;547:10;548:\
    10;551:10;549:10;550:10;552:10;553:;553:10;554:;555:;556:;557:;556:10;557:10;558:;559:;559\
    :10;560:;561:;562:;563:;564:;563:10;564:10;565:;566:;566:10;567:;568:;569:;569:10"
/-- The recorded number of reversed routes for row 014. -/
def RouteRow014Reversals : ℕ := 26

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 144) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow014Reversals j.val == 1)
    (14, 14 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 144, RouteRow014Check j :=
  Scan338345.checkRow (w := 144) RouteRow014 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow014Reversals j == 1)
    (14, 14 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 019. -/
def RouteRow019 : Array (Route 2) := doubleRoutes% "570:;571:;572:;573:;572:1;573:1;574:;575:;\
    574:1;575:1;576:;577:;578:;579:;580:;580:1;581:;582:;582:1;583:;584:;585:;586:;587:;588:;5\
    89:;590:;591:;592:;593:;594:;595:;596:;597:;598:;599:;600:;601:;602:;603:;604:;605:;606:;6\
    07:;608:;609:;610:;611:;612:;613:;614:;615:;616:;617:;618:;619:;620:;621:;622:;585:1;586:1\
    \x3b589:1;590:1;587:0;588:1;593:1;594:1;591:1;592:1;595:1;596:1;597:1;598:1;600:1;599:1;60\
    1:1;603:1;602:1;604:1;605:1;606:1;608:1;607:1;610:1;609:1;611:1;612:1;613:1;614:1;616:1;61\
    5:1;617:1;619:1;618:1;620:1;621:1;622:1;623:;624:;624:1;625:;625:1;626:;627:;627:1;628:;62\
    9:;629:1;630:;631:;631:1;632:;633:;633:1;634:;635:;635:1;636:;636:1;637:;638:;639:;639:1;6\
    40:;641:;641:1;642:;643:;643:1;644:;645:;646:;646:1;647:;648:;648:1;649:;649:1;650:"
/-- The recorded number of reversed routes for row 019. -/
def RouteRow019Reversals : ℕ := 9223372036854775808

/-- The route validity condition for a column of row 019. -/
abbrev RouteRow019Check (j : Fin 139) : Prop :=
  let route := (RouteRow019[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow019Reversals j.val == 1)
    (19, 19 + j.val) = true

theorem RouteRow019OK : ∀ j : Fin 139, RouteRow019Check j :=
  Scan338345.checkRow (w := 139) RouteRow019 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow019Reversals j == 1)
    (19, 19 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The flag-action routes for row index 020. -/
def RouteRow020 : Array (Route 2) := doubleRoutes% "651:;652:;653:;652:1;653:1;654:;655:;654:1\
    \x3b655:1;656:;657:;658:;659:;660:;660:1;661:;662:;662:1;663:;664:;665:;666:;588:10;667:;6\
    68:;669:;670:;671:;672:;673:;674:;675:;676:;677:;678:;679:;680:;681:;682:;683:;684:;685:;6\
    86:;687:;688:;689:;690:;691:;692:;693:;694:;695:;696:;697:;698:;699:;700:;701:;665:1;666:1\
    \x3b668:1;669:1;588:0;667:0;672:1;673:1;670:1;671:1;674:1;675:1;676:1;677:1;679:1;678:1;68\
    0:1;682:1;681:1;683:1;684:1;685:1;687:1;686:1;689:1;688:1;690:1;691:1;692:1;693:1;695:1;69\
    4:1;696:1;698:1;697:1;699:1;700:1;701:1;702:;703:;703:1;704:;704:1;705:;706:;706:1;707:;70\
    8:;708:1;709:;710:;710:1;711:;712:;712:1;713:;714:;714:1;715:;715:1;716:;717:;718:;718:1;7\
    19:;720:;720:1;721:;722:;722:1;723:;724:;725:;725:1;726:;727:;727:1;728:;728:1;729:"
/-- The recorded number of reversed routes for row 020. -/
def RouteRow020Reversals : ℕ := 13835058055286358016

/-- The route validity condition for a column of row 020. -/
abbrev RouteRow020Check (j : Fin 138) : Prop :=
  let route := (RouteRow020[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow020Reversals j.val == 1)
    (20, 20 + j.val) = true

theorem RouteRow020OK : ∀ j : Fin 138, RouteRow020Check j :=
  Scan338345.checkRow (w := 138) RouteRow020 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow020Reversals j == 1)
    (20, 20 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 021. -/
def RouteRow021 : Array (Route 2) := doubleRoutes% "730:;731:;732:;733:;734:;735:;736:;737:;73\
    8:;739:;740:;741:;742:;743:;744:;745:;746:;747:;748:;749:;750:;585:10;665:10;751:;752:;753\
    :;754:;755:;756:;757:;758:;759:;760:;761:;762:;763:;764:;765:;766:;767:;768:;769:;770:;771\
    :;772:;773:;774:;775:;776:;777:;778:;779:;780:;781:;782:;783:;784:;751:0;785:;786:;787:;58\
    9:0;668:0;788:;789:;790:;791:;792:;793:;794:;795:;796:;797:;798:;799:;800:;801:;802:;803:;\
    804:;805:;806:;807:;808:;809:;810:;811:;812:;813:;814:;815:;816:;817:;818:;819:;820:;821:;\
    822:;823:;824:;825:;826:;827:;828:;829:;830:;831:;832:;833:;834:;835:;836:;837:;838:;839:;\
    840:;841:;842:;843:;844:;845:;846:;847:;848:;849:;850:;851:;852:;853:;854:;855:;856:;857:;\
    858:;859:;860:;861:"
/-- The recorded number of reversed routes for row 021. -/
def RouteRow021Reversals : ℕ := 7061644215723229184

/-- The route validity condition for a column of row 021. -/
abbrev RouteRow021Check (j : Fin 137) : Prop :=
  let route := (RouteRow021[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow021Reversals j.val == 1)
    (21, 21 + j.val) = true

theorem RouteRow021OK : ∀ j : Fin 137, RouteRow021Check j :=
  Scan338345.checkRow (w := 137) RouteRow021 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow021Reversals j == 1)
    (21, 21 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 022. -/
def RouteRow022 : Array (Route 2) := doubleRoutes% "862:;733:1;863:;864:;865:;866:;867:;868:;869:;\
    870:;871:;872:;873:;874:;875:;876:;877:;878:;750:10;879:;586:10;666:10;785:00;880:;881:;882:;8\
    83:;884:;885:;886:;887:;888:;889:;890:;891:;892:;893:;894:;895:;896:;897:;898:;899:;900:;901:;\
    902:;903:;904:;905:;906:;907:;908:;909:;910:;911:;912:;752:0;880:0;787:01;913:;590:0;669:0;914\
    :;915:;916:;917:;918:;919:;920:;921:;922:;923:;924:;925:;926:;927:;928:;929:;930:;931:;932:;93\
    3:;934:;935:;936:;937:;938:;939:;940:;941:;942:;943:;944:;945:;946:;947:;948:;949:;950:;951:;9\
    52:;953:;954:;955:;956:;957:;958:;959:;960:;961:;962:;963:;964:;965:;966:;967:;968:;969:;970:;\
    971:;972:;973:;974:;975:;976:;977:;978:;979:;980:;981:;982:;983:;984:;985:;986:;987:"
/-- The recorded number of reversed routes for row 022. -/
def RouteRow022Reversals : ℕ := 3963167672093638658

/-- The route validity condition for a column of row 022. -/
abbrev RouteRow022Check (j : Fin 136) : Prop :=
  let route := (RouteRow022[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow022Reversals j.val == 1)
    (22, 22 + j.val) = true

theorem RouteRow022OK : ∀ j : Fin 136, RouteRow022Check j :=
  Scan338345.checkRow (w := 136) RouteRow022 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow022Reversals j == 1)
    (22, 22 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 025. -/
def RouteRow025 : Array (Route 2) := doubleRoutes% "988:;989:;990:;991:;992:;993:;994:;995:;99\
    6:;997:;998:;999:;1000:;1001:;1002:;753:10;881:10;591:10;670:10;790:00;916:00;1003:;1004:;\
    1005:;1006:;1007:;1008:;1009:;1010:;1011:;1012:;1013:;1014:;1015:;1016:;1017:;1018:;1019:;\
    1020:;1021:;1022:;1023:;1024:;1025:;1026:;1027:;1028:;1029:;1030:;1031:;1032:;1033:;1034:;\
    757:0;885:0;792:01;918:01;595:0;674:0;1035:;1036:;1007:0;1037:;1038:;1039:;1040:;1041:;104\
    2:;1043:;1044:;1045:;1046:;1047:;1048:;1049:;1050:;1051:;1052:;1053:;1054:;1055:;1056:;105\
    7:;1058:;1059:;1060:;1061:;1062:;1063:;1064:;1065:;1066:;1067:;1068:;1069:;1070:;1071:;107\
    2:;1073:;1074:;1075:;1076:;1077:;1078:;1079:;1080:;1081:;1082:;1083:;1084:;1085:;1086:;108\
    7:;1088:;1089:;1090:;1091:;1092:;1093:;1094:;1095:;1096:;1097:;1098:;1099:;1100:;1101:;110\
    2:;1103:;1104:;1105:;1106:;1107:"
/-- The recorded number of reversed routes for row 025. -/
def RouteRow025Reversals : ℕ := 2873296562264440832

/-- The route validity condition for a column of row 025. -/
abbrev RouteRow025Check (j : Fin 133) : Prop :=
  let route := (RouteRow025[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow025Reversals j.val == 1)
    (25, 25 + j.val) = true

theorem RouteRow025OK : ∀ j : Fin 133, RouteRow025Check j :=
  Scan338345.checkRow (w := 133) RouteRow025 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow025Reversals j == 1)
    (25, 25 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The flag-action routes for row index 026. -/
def RouteRow026 : Array (Route 2) := doubleRoutes% "1108:;991:1;1109:;1110:;1111:;1112:;1113:;1114\
    :;1115:;1116:;1117:;1118:;1119:;1120:;754:10;882:10;592:10;671:10;791:00;917:00;1004:10;1121:;\
    1122:;1123:;1037:00;1124:;1125:;1126:;1127:;1128:;1129:;1130:;1131:;1132:;1133:;1134:;1135:;11\
    36:;1137:;1138:;1139:;1140:;1141:;1142:;1143:;1144:;1145:;1146:;1147:;1148:;1149:;1150:;758:0;\
    886:0;793:01;919:01;596:0;675:0;1151:;1152:;1008:0;1124:0;1039:01;1153:;1154:;1155:;1156:;1157\
    :;1158:;1159:;1160:;1161:;1162:;1163:;1164:;1165:;1166:;1167:;1168:;1169:;1170:;1171:;1172:;11\
    73:;1174:;1175:;1176:;1177:;1178:;1179:;1180:;1181:;1182:;1183:;1184:;1185:;1186:;1187:;1188:;\
    1189:;1190:;1191:;1192:;1193:;1194:;1195:;1196:;1197:;1198:;1199:;1200:;1201:;1202:;1203:;1204\
    :;1205:;1206:;1207:;1208:;1209:;1210:;1211:;1212:;1213:;1214:;1215:;1216:;1217:;1218:;1219:;12\
    20:;1221:"
/-- The recorded number of reversed routes for row 026. -/
def RouteRow026Reversals : ℕ := 8354177308791128066

/-- The route validity condition for a column of row 026. -/
abbrev RouteRow026Check (j : Fin 132) : Prop :=
  let route := (RouteRow026[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow026Reversals j.val == 1)
    (26, 26 + j.val) = true

theorem RouteRow026OK : ∀ j : Fin 132, RouteRow026Check j :=
  Scan338345.checkRow (w := 132) RouteRow026 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow026Reversals j == 1)
    (26, 26 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 029. -/
def RouteRow029 : Array (Route 2) := doubleRoutes% "1222:;1223:;1224:;1225:;1226:;1226:1;1227:\
    \x3b1228:;1228:1;1229:;1230:;759:10;887:10;597:10;676:10;794:00;920:00;1009:10;1125:10;123\
    1:;1232:;1040:00;1154:00;1233:;1234:;1235:;1236:;1237:;1238:;1239:;1240:;1241:;1242:;1243:\
    \x3b1244:;1245:;1246:;1247:;1248:;1249:;1250:;1251:;1252:;1253:;1254:;1255:;1256:;1257:;12\
    58:;759:0;887:0;794:01;920:01;597:0;676:0;1231:1;1232:1;1009:0;1125:0;1040:01;1154:01;1233\
    :0;1234:1;1236:1;1235:1;1237:1;1239:1;1238:1;1240:1;1241:1;1242:1;1244:1;1243:1;1246:1;124\
    5:1;1247:1;1248:1;1249:1;1250:1;1252:1;1251:1;1253:1;1255:1;1254:1;1256:1;1257:1;1258:1;12\
    59:;1260:;1260:1;1261:;1261:1;1262:;1263:;1263:1;1264:;1265:;1265:1;1266:;1267:;1267:1;126\
    8:;1269:;1269:1;1270:;1271:;1271:1;1272:;1272:1;1273:;1274:;1275:;1275:1;1276:;1277:;1277:\
    1;1278:;1279:;1279:1;1280:;1281:;1282:;1282:1;1283:;1284:;1284:1;1285:;1285:1;1286:"
/-- The recorded number of reversed routes for row 029. -/
def RouteRow029Reversals : ℕ := 4503036677423888384

/-- The route validity condition for a column of row 029. -/
abbrev RouteRow029Check (j : Fin 129) : Prop :=
  let route := (RouteRow029[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow029Reversals j.val == 1)
    (29, 29 + j.val) = true

theorem RouteRow029OK : ∀ j : Fin 129, RouteRow029Check j :=
  Scan338345.checkRow (w := 129) RouteRow029 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow029Reversals j == 1)
    (29, 29 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 030. -/
def RouteRow030 : Array (Route 2) := doubleRoutes% "1287:;1288:;1289:;1290:;1290:1;1291:;1292:\
    \x3b1292:1;1293:;1294:;755:10;883:10;593:10;672:10;788:00;914:00;1005:10;1122:10;1295:;129\
    6:;1035:00;1151:00;1231:10;1297:;1298:;1299:;1300:;1301:;1302:;1303:;1304:;1305:;1306:;130\
    7:;1308:;1309:;1310:;1311:;1312:;1313:;1314:;1315:;1316:;1317:;1318:;1319:;1320:;1321:;755\
    :0;883:0;788:01;914:01;593:0;672:0;1295:0;1296:1;1005:0;1122:0;1035:01;1151:01;1231:0;1297\
    :1;1299:1;1298:1;1300:1;1302:1;1301:1;1303:1;1304:1;1305:1;1307:1;1306:1;1309:1;1308:1;131\
    0:1;1311:1;1312:1;1313:1;1315:1;1314:1;1316:1;1318:1;1317:1;1319:1;1320:1;1321:1;1322:;132\
    3:;1323:1;1324:;1324:1;1325:;1326:;1326:1;1327:;1328:;1328:1;1329:;1330:;1330:1;1331:;1332\
    :;1332:1;1333:;1334:;1334:1;1335:;1335:1;1336:;1337:;1338:;1338:1;1339:;1340:;1340:1;1341:\
    \x3b1342:;1342:1;1343:;1344:;1345:;1345:1;1346:;1347:;1347:1;1348:;1348:1;1349:"
/-- The recorded number of reversed routes for row 030. -/
def RouteRow030Reversals : ℕ := 2269532737225620480

/-- The route validity condition for a column of row 030. -/
abbrev RouteRow030Check (j : Fin 128) : Prop :=
  let route := (RouteRow030[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow030Reversals j.val == 1)
    (30, 30 + j.val) = true

theorem RouteRow030OK : ∀ j : Fin 128, RouteRow030Check j :=
  Scan338345.checkRow (w := 128) RouteRow030 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow030Reversals j == 1)
    (30, 30 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 031. -/
def RouteRow031 : Array (Route 2) := doubleRoutes% "1350:;1351:;1352:;1352:1;1353:;1354:;1354:\
    1;1355:;1356:;756:10;884:10;594:10;673:10;789:00;915:00;1006:10;1123:10;1296:10;1357:;1036\
    :00;1152:00;1232:10;1358:;1359:;1360:;1361:;1362:;1363:;1364:;1365:;1366:;1367:;1368:;1369\
    :;1370:;1371:;1372:;1373:;1374:;1375:;1376:;1377:;1378:;1379:;1380:;1381:;1382:;756:0;884:\
    0;789:01;915:01;594:0;673:0;1296:0;1357:0;1006:0;1123:0;1036:01;1152:01;1232:0;1358:1;1360\
    :1;1359:1;1361:1;1363:1;1362:1;1364:1;1365:1;1366:1;1368:1;1367:1;1370:1;1369:1;1371:1;137\
    2:1;1373:1;1374:1;1376:1;1375:1;1377:1;1379:1;1378:1;1380:1;1381:1;1382:1;1383:;1384:;1384\
    :1;1385:;1385:1;1386:;1387:;1387:1;1388:;1389:;1389:1;1390:;1391:;1391:1;1392:;1393:;1393:\
    1;1394:;1395:;1395:1;1396:;1396:1;1397:;1398:;1399:;1399:1;1400:;1401:;1401:1;1402:;1403:;\
    1403:1;1404:;1405:;1406:;1406:1;1407:;1408:;1408:1;1409:;1409:1;1410:"
/-- The recorded number of reversed routes for row 031. -/
def RouteRow031Reversals : ℕ := 1152780767122423296

/-- The route validity condition for a column of row 031. -/
abbrev RouteRow031Check (j : Fin 127) : Prop :=
  let route := (RouteRow031[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow031Reversals j.val == 1)
    (31, 31 + j.val) = true

theorem RouteRow031OK : ∀ j : Fin 127, RouteRow031Check j :=
  Scan338345.checkRow (w := 127) RouteRow031 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow031Reversals j == 1)
    (31, 31 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 2) := doubleRoutes% "1411:;1412:;1412:1;1413:;1414:;1414:1;1415:;14\
    16:;761:10;889:10;599:10;678:10;797:00;923:00;1011:10;1127:10;1298:10;1359:10;1043:00;1157:00;\
    1235:10;1417:;1418:;1419:;1420:;1421:;1422:;1423:;1424:;1425:;1426:;1427:;1428:;1429:;1430:;14\
    31:;1432:;1433:;1434:;1435:;1436:;1437:;1438:;1439:;1440:;1441:;761:0;889:0;797:01;923:01;599:\
    0;678:0;1298:0;1359:0;1011:0;1127:0;1043:01;1157:01;1235:0;1417:1;1419:1;1418:0;1420:1;1422:1;\
    1421:1;1423:1;1424:1;1425:1;1427:1;1426:1;1429:1;1428:1;1430:1;1431:1;1432:1;1433:1;1435:1;143\
    4:1;1436:1;1438:1;1437:1;1439:1;1440:1;1441:1;1442:;1443:;1443:1;1444:;1444:1;1445:;1446:;1446\
    :1;1447:;1448:;1448:1;1449:;1450:;1450:1;1451:;1452:;1452:1;1453:;1454:;1454:1;1455:;1455:1;14\
    56:;1457:;1458:;1458:1;1459:;1460:;1460:1;1461:;1462:;1462:1;1463:;1464:;1465:;1465:1;1466:;14\
    67:;1467:1;1468:;1468:1;1469:"
/-- The recorded number of reversed routes for row 032. -/
def RouteRow032Reversals : ℕ := 2882233392775036672

/-- The route validity condition for a column of row 032. -/
abbrev RouteRow032Check (j : Fin 126) : Prop :=
  let route := (RouteRow032[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow032Reversals j.val == 1)
    (32, 32 + j.val) = true

theorem RouteRow032OK : ∀ j : Fin 126, RouteRow032Check j :=
  Scan338345.checkRow (w := 126) RouteRow032 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow032Reversals j == 1)
    (32, 32 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 033. -/
def RouteRow033 : Array (Route 2) := doubleRoutes% "1470:;1471:;1472:;1473:;1474:;1475:;1476:;\
    760:10;888:10;598:10;677:10;795:00;921:00;1010:10;1126:10;1297:10;1358:10;1041:00;1155:00;\
    1234:10;1477:;1417:10;1478:;1479:;1480:;1481:;1482:;1483:;1484:;1485:;1486:;1487:;1488:;14\
    89:;1490:;1491:;1492:;1493:;1494:;1495:;1496:;1497:;1498:;1499:;1500:;762:0;890:0;796:01;9\
    22:01;600:0;679:0;1299:0;1360:0;1012:0;1128:0;1042:01;1156:01;1236:0;1478:0;1501:;1419:0;1\
    502:;1503:;1504:;1505:;1506:;1507:;1508:;1509:;1510:;1511:;1512:;1513:;1514:;1515:;1516:;1\
    517:;1518:;1519:;1520:;1521:;1522:;1523:;1524:;1525:;1526:;1527:;1528:;1529:;1530:;1531:;1\
    532:;1533:;1534:;1535:;1536:;1537:;1538:;1539:;1540:;1541:;1542:;1543:;1544:;1545:;1546:;1\
    547:;1548:;1549:;1550:;1551:;1552:;1553:;1554:;1555:;1556:;1557:;1558:;1559:;1560:;1561:;1\
    562:;1563:;1564:;1565:"
/-- The recorded number of reversed routes for row 033. -/
def RouteRow033Reversals : ℕ := 1729347072541327232

/-- The route validity condition for a column of row 033. -/
abbrev RouteRow033Check (j : Fin 125) : Prop :=
  let route := (RouteRow033[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow033Reversals j.val == 1)
    (33, 33 + j.val) = true

theorem RouteRow033OK : ∀ j : Fin 125, RouteRow033Check j :=
  Scan338345.checkRow (w := 125) RouteRow033 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow033Reversals j == 1)
    (33, 33 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 035. -/
def RouteRow035 : Array (Route 2) := doubleRoutes% "1566:;1567:;1567:1;1568:;1569:;763:10;891:10;6\
    01:10;680:10;798:00;924:00;1013:10;1129:10;1300:10;1361:10;1044:00;1158:00;1237:10;1479:10;142\
    0:10;1502:00;1570:;1571:;1572:;1573:;1574:;1575:;1576:;1577:;1578:;1579:;1580:;1581:;1582:;158\
    3:;1584:;1585:;1586:;1587:;1588:;1589:;1590:;1591:;763:0;891:0;798:01;924:01;601:0;680:0;1300:\
    0;1361:0;1013:0;1129:0;1044:01;1158:01;1237:0;1479:0;1502:01;1420:0;1570:0;1572:1;1571:1;1573:\
    1;1574:1;1575:1;1577:1;1576:1;1579:1;1578:1;1580:1;1581:1;1582:1;1583:1;1585:1;1584:1;1586:1;1\
    588:1;1587:1;1589:1;1590:1;1591:1;1592:;1593:;1593:1;1594:;1594:1;1595:;1596:;1596:1;1597:;159\
    8:;1598:1;1599:;1600:;1600:1;1601:;1602:;1602:1;1603:;1604:;1604:1;1605:;1605:1;1606:;1607:;16\
    08:;1608:1;1609:;1610:;1610:1;1611:;1612:;1612:1;1613:;1614:;1615:;1615:1;1616:;1617:;1617:1;1\
    618:;1618:1;1619:"
/-- The recorded number of reversed routes for row 035. -/
def RouteRow035Reversals : ℕ := 1152912708515921888

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 123) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow035Reversals j.val == 1)
    (35, 35 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 123, RouteRow035Check j :=
  Scan338345.checkRow (w := 123) RouteRow035 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow035Reversals j == 1)
    (35, 35 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 2) := doubleRoutes% "1620:;1621:;1622:;1623:;764:10;892:10;602:\
    10;681:10;800:00;926:00;1014:10;1130:10;1301:10;1362:10;1046:00;1160:00;1238:10;1480:10;14\
    21:10;1504:00;1571:10;1624:;1625:;1626:;1627:;1628:;1629:;1630:;1631:;1632:;1633:;1634:;16\
    35:;1636:;1637:;1638:;1639:;1640:;1641:;1642:;1643:;1644:;766:0;894:0;801:01;927:01;604:0;\
    683:0;1303:0;1364:0;1016:0;1132:0;1047:01;1161:01;1240:0;1482:0;1505:01;1423:0;1573:0;1645\
    :;1626:0;1646:;1647:;1648:;1649:;1650:;1651:;1652:;1653:;1654:;1655:;1656:;1657:;1658:;165\
    9:;1660:;1661:;1662:;1663:;1664:;1665:;1666:;1667:;1668:;1669:;1670:;1671:;1672:;1673:;167\
    4:;1675:;1676:;1677:;1678:;1679:;1680:;1681:;1682:;1683:;1684:;1685:;1686:;1687:;1688:;168\
    9:;1690:;1691:;1692:;1693:;1694:;1695:;1696:;1697:;1698:;1699:;1700:;1701:;1702:;1703:;170\
    4:;1705:;1706:"
/-- The recorded number of reversed routes for row 036. -/
def RouteRow036Reversals : ℕ := 1729377858865856496

/-- The route validity condition for a column of row 036. -/
abbrev RouteRow036Check (j : Fin 122) : Prop :=
  let route := (RouteRow036[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow036Reversals j.val == 1)
    (36, 36 + j.val) = true

theorem RouteRow036OK : ∀ j : Fin 122, RouteRow036Check j :=
  Scan338345.checkRow (w := 122) RouteRow036 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow036Reversals j == 1)
    (36, 36 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The flag-action routes for row index 038. -/
def RouteRow038 : Array (Route 2) := doubleRoutes% "1707:;1708:;767:10;895:10;605:10;684:10;80\
    2:00;928:00;1017:10;1133:10;1304:10;1365:10;1048:00;1162:00;1241:10;1483:10;1424:10;1506:0\
    0;1574:10;1627:10;1709:;1647:00;1710:;1711:;1712:;1713:;1714:;1715:;1716:;1717:;1718:;1719\
    :;1720:;1721:;1722:;1723:;1724:;1725:;1726:;1727:;767:0;895:0;802:01;928:01;605:0;684:0;13\
    04:0;1365:0;1017:0;1133:0;1048:01;1162:01;1241:0;1483:0;1506:01;1424:0;1574:0;1709:1;1627:\
    0;1647:01;1710:0;1711:1;1713:1;1712:1;1715:1;1714:1;1716:1;1717:1;1718:1;1719:1;1721:1;172\
    0:1;1722:1;1724:1;1723:1;1725:1;1726:1;1727:1;1728:;1729:;1729:1;1730:;1730:1;1731:;1732:;\
    1732:1;1733:;1734:;1734:1;1735:;1736:;1736:1;1737:;1738:;1738:1;1739:;1740:;1740:1;1741:;1\
    741:1;1742:;1743:;1744:;1744:1;1745:;1746:;1746:1;1747:;1748:;1748:1;1749:;1750:;1751:;175\
    1:1;1752:;1753:;1753:1;1754:;1754:1;1755:"
/-- The recorded number of reversed routes for row 038. -/
def RouteRow038Reversals : ℕ := 2161726721629356028

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 120) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow038Reversals j.val == 1)
    (38, 38 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 120, RouteRow038Check j :=
  Scan338345.checkRow (w := 120) RouteRow038 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow038Reversals j == 1)
    (38, 38 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 2) := doubleRoutes% "1756:;765:10;893:10;603:10;682:10;799:00;9\
    25:00;1015:10;1131:10;1302:10;1363:10;1045:00;1159:00;1239:10;1481:10;1422:10;1503:00;1572\
    :10;1625:10;1757:;1645:00;1709:10;1758:;1759:;1760:;1761:;1762:;1763:;1764:;1765:;1766:;17\
    67:;1768:;1769:;1770:;1771:;1772:;1773:;1774:;765:0;893:0;799:01;925:01;603:0;682:0;1302:0\
    \x3b1363:0;1015:0;1131:0;1045:01;1159:01;1239:0;1481:0;1503:01;1422:0;1572:0;1757:0;1625:0\
    \x3b1645:01;1709:0;1758:1;1760:1;1759:1;1762:1;1761:1;1763:1;1764:1;1765:1;1766:1;1768:1;1\
    767:1;1769:1;1771:1;1770:1;1772:1;1773:1;1774:1;1775:;1776:;1776:1;1777:;1777:1;1778:;1779\
    :;1779:1;1780:;1781:;1781:1;1782:;1783:;1783:1;1784:;1785:;1785:1;1786:;1787:;1787:1;1788:\
    \x3b1788:1;1789:;1790:;1791:;1791:1;1792:;1793:;1793:1;1794:;1795:;1795:1;1796:;1797:;1798\
    :;1798:1;1799:;1800:;1800:1;1801:;1801:1;1802:"
/-- The recorded number of reversed routes for row 039. -/
def RouteRow039Reversals : ℕ := 1152920954854703102

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 119) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow039Reversals j.val == 1)
    (39, 39 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 119, RouteRow039Check j :=
  Scan338345.checkRow (w := 119) RouteRow039 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow039Reversals j == 1)
    (39, 39 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 061. -/
def RouteRow061 : Array (Route 2) := doubleRoutes% "1803:;1804:;1805:;1806:;1807:;1808:;1809:;1810\
    :;1811:;1812:;1813:;1814:;1815:;1816:;1817:;1818:;1819:;821:0;947:0;822:01;948:01;624:0;703:0;\
    1323:0;1384:0;1067:0;1181:0;1068:01;1182:01;1260:0;1525:0;1526:01;1443:0;1593:0;1776:0;1666:0;\
    1667:01;1729:0;1820:;1821:;1822:;1823:;1824:;1825:;1826:;1827:;1828:;1829:;1830:;1831:;1832:;1\
    833:;1834:;1835:;1836:;1837:;1822:00;1838:;1839:;1840:;1841:;1842:;1843:;1844:;1845:;1846:;184\
    7:;1848:;1849:;1850:;1851:;1852:;1853:;1854:;1855:;1856:;1857:;1858:;1859:;1860:;1861:;1862:;1\
    863:;1864:;1865:;1866:;1867:;1868:;1869:;1870:;1871:;1872:;1873:;1874:;1875:;1876:;1877:"
/-- The recorded number of reversed routes for row 061. -/
def RouteRow061Reversals : ℕ := 72057868915703808

/-- The route validity condition for a column of row 061. -/
abbrev RouteRow061Check (j : Fin 97) : Prop :=
  let route := (RouteRow061[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow061Reversals j.val == 1)
    (61, 61 + j.val) = true

theorem RouteRow061OK : ∀ j : Fin 97, RouteRow061Check j :=
  Scan338345.checkRow (w := 97) RouteRow061 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow061Reversals j == 1)
    (61, 61 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 063. -/
def RouteRow063 : Array (Route 2) := doubleRoutes% "1878:;1879:;1880:;1881:;1880:10;1881:10;18\
    82:;1882:10;1883:;1884:;1885:;1886:;1887:;1886:10;1887:10;820:0;946:0;820:01;946:01;623:0;\
    702:0;1322:0;1383:0;1066:0;1180:0;1066:01;1180:01;1259:0;1524:0;1524:01;1442:0;1592:0;1775\
    :0;1665:0;1665:01;1728:0;1821:1;1888:;1837:0;1889:;1890:;1891:;1892:;1893:;1894:;1895:;189\
    6:;1897:;1898:;1899:;1900:;1901:;1902:;1888:00;1821:00;1837:01;1889:10;1892:10;1890:10;189\
    1:10;1893:10;1895:10;1894:10;1896:10;1897:10;1898:10;1901:10;1899:10;1900:10;1902:10;1903:\
    \x3b1903:10;1904:;1905:;1906:;1907:;1906:10;1907:10;1908:;1909:;1909:10;1910:;1911:;1912:;\
    1913:;1914:;1913:10;1914:10;1915:;1916:;1916:10;1917:;1918:;1919:;1919:10"
/-- The recorded number of reversed routes for row 063. -/
def RouteRow063Reversals : ℕ := 63050807100014592

/-- The route validity condition for a column of row 063. -/
abbrev RouteRow063Check (j : Fin 95) : Prop :=
  let route := (RouteRow063[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow063Reversals j.val == 1)
    (63, 63 + j.val) = true

theorem RouteRow063OK : ∀ j : Fin 95, RouteRow063Check j :=
  Scan338345.checkRow (w := 95) RouteRow063 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow063Reversals j == 1)
    (63, 63 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block340
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The flag-action routes for row index 064. -/
def RouteRow064 : Array (Route 2) := doubleRoutes% "1920:;1921:;1922:;1921:10;1922:10;1923:;1923:1\
    0;1924:;1925:;1926:;1927:;1928:;1927:10;1928:10;825:0;951:0;825:01;951:01;626:0;705:0;1325:0;1\
    386:0;1071:0;1185:0;1071:01;1185:01;1262:0;1529:0;1529:01;1445:0;1595:0;1778:0;1670:0;1670:01;\
    1731:0;1824:1;1890:1;1841:0;1929:;1930:;1931:;1932:;1933:;1934:;1935:;1936:;1937:;1938:;1939:;\
    1940:;1941:;1942:;1890:00;1824:00;1841:01;1929:10;1932:10;1930:00;1931:10;1933:10;1935:10;1934\
    :10;1936:10;1937:10;1938:10;1941:10;1939:10;1940:10;1942:10;1943:;1943:10;1944:;1945:;1946:;19\
    47:;1946:10;1947:10;1948:;1949:;1949:10;1950:;1951:;1952:;1953:;1954:;1953:10;1954:10;1955:;19\
    56:;1956:10;1957:;1958:;1959:;1959:10"
/-- The recorded number of reversed routes for row 064. -/
def RouteRow064Reversals : ℕ := 175640660345339904

/-- The route validity condition for a column of row 064. -/
abbrev RouteRow064Check (j : Fin 94) : Prop :=
  let route := (RouteRow064[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow064Reversals j.val == 1)
    (64, 64 + j.val) = true

theorem RouteRow064OK : ∀ j : Fin 94, RouteRow064Check j :=
  Scan338345.checkRow (w := 94) RouteRow064 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow064Reversals j == 1)
    (64, 64 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 065. -/
def RouteRow065 : Array (Route 2) := doubleRoutes% "1960:;1961:;1962:;1963:;1964:;1965:;1966:;1967\
    :;1968:;1969:;1970:;1971:;1972:;823:0;949:0;824:01;950:01;625:0;704:0;1324:0;1385:0;1069:0;118\
    3:0;1070:01;1184:01;1261:0;1527:0;1528:01;1444:0;1594:0;1777:0;1668:0;1669:01;1730:0;1823:1;18\
    89:1;1839:0;1973:;1929:1;1974:;1975:;1976:;1977:;1978:;1979:;1980:;1981:;1982:;1983:;1984:;198\
    5:;1892:00;1826:00;1840:01;1975:00;1986:;1932:00;1987:;1988:;1989:;1990:;1991:;1992:;1993:;199\
    4:;1995:;1996:;1997:;1998:;1999:;2000:;2001:;2002:;2003:;2004:;2005:;2006:;2007:;2008:;2009:;2\
    010:;2011:;2012:;2013:;2014:;2015:;2016:;2017:;2018:;2019:;2020:;2021:;2022:"
/-- The recorded number of reversed routes for row 065. -/
def RouteRow065Reversals : ℕ := 105835003560058880

/-- The route validity condition for a column of row 065. -/
abbrev RouteRow065Check (j : Fin 93) : Prop :=
  let route := (RouteRow065[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow065Reversals j.val == 1)
    (65, 65 + j.val) = true

theorem RouteRow065OK : ∀ j : Fin 93, RouteRow065Check j :=
  Scan338345.checkRow (w := 93) RouteRow065 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow065Reversals j == 1)
    (65, 65 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 066. -/
def RouteRow066 : Array (Route 2) := doubleRoutes% "2023:;1963:10;2024:;2025:;2026:;2027:;2028\
    :;2029:;2030:;2031:;2032:;2033:;826:0;952:0;827:01;953:01;627:0;706:0;1326:0;1387:0;1072:0\
    \x3b1186:0;1073:01;1187:01;1263:0;1530:0;1531:01;1446:0;1596:0;1779:0;1671:0;1672:01;1732:\
    0;1825:1;1891:1;1842:0;1974:1;1931:1;2034:;1987:0;2035:;2036:;2037:;2038:;2039:;2040:;2041\
    :;2042:;2043:;2044:;1893:00;1827:00;1843:01;1976:00;1988:01;1933:00;2035:00;2045:;2046:;20\
    47:;2048:;2049:;2050:;2051:;2052:;2053:;2054:;2055:;2056:;2057:;2058:;2059:;2060:;2061:;20\
    62:;2063:;2064:;2065:;2066:;2067:;2068:;2069:;2070:;2071:;2072:;2073:;2074:;2075:;2076:;20\
    77:;2078:;2079:"
/-- The recorded number of reversed routes for row 066. -/
def RouteRow066Reversals : ℕ := 142990112802729986

/-- The route validity condition for a column of row 066. -/
abbrev RouteRow066Check (j : Fin 92) : Prop :=
  let route := (RouteRow066[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow066Reversals j.val == 1)
    (66, 66 + j.val) = true

theorem RouteRow066OK : ∀ j : Fin 92, RouteRow066Check j :=
  Scan338345.checkRow (w := 92) RouteRow066 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow066Reversals j == 1)
    (66, 66 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 069. -/
def RouteRow069 : Array (Route 2) := doubleRoutes% "2080:;2081:;2082:;2083:;2084:;2085:;2086:;2087\
    :;2088:;829:0;955:0;830:01;956:01;629:0;708:0;1328:0;1389:0;1075:0;1189:0;1076:01;1190:01;1265\
    :0;1533:0;1534:01;1448:0;1598:0;1781:0;1674:0;1675:01;1734:0;1828:1;1894:1;1845:0;1977:1;1934:\
    1;2036:1;1990:0;2047:0;2089:;2090:;2091:;2092:;2093:;2094:;2095:;2096:;2097:;1896:00;1830:00;1\
    846:01;1979:00;1991:01;1936:00;2038:00;2048:01;2098:;2091:00;2099:;2100:;2101:;2102:;2103:;210\
    4:;2105:;2106:;2107:;2108:;2109:;2110:;2111:;2112:;2113:;2114:;2115:;2116:;2117:;2118:;2119:;2\
    120:;2121:;2122:;2123:;2124:;2125:;2126:;2127:;2128:;2129:;2130:"
/-- The recorded number of reversed routes for row 069. -/
def RouteRow069Reversals : ℕ := 107945928446443008

/-- The route validity condition for a column of row 069. -/
abbrev RouteRow069Check (j : Fin 89) : Prop :=
  let route := (RouteRow069[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow069Reversals j.val == 1)
    (69, 69 + j.val) = true

theorem RouteRow069OK : ∀ j : Fin 89, RouteRow069Check j :=
  Scan338345.checkRow (w := 89) RouteRow069 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow069Reversals j == 1)
    (69, 69 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The flag-action routes for row index 071. -/
def RouteRow071 : Array (Route 2) := doubleRoutes% "2131:;2132:;2133:;2134:;2135:;2134:10;2135\
    :10;828:0;954:0;828:01;954:01;628:0;707:0;1327:0;1388:0;1074:0;1188:0;1074:01;1188:01;1264\
    :0;1532:0;1532:01;1447:0;1597:0;1780:0;1673:0;1673:01;1733:0;1829:1;1895:1;1844:0;1978:1;1\
    935:1;2037:1;1989:0;2046:0;2090:1;2136:;2098:0;2137:;2138:;2139:;2140:;2141:;2142:;1895:00\
    \x3b1829:00;1844:01;1978:00;1989:01;1935:00;2037:00;2046:01;2136:00;2090:00;2098:01;2137:1\
    0;2138:10;2141:10;2139:10;2140:10;2142:10;2143:;2143:10;2144:;2145:;2146:;2147:;2146:10;21\
    47:10;2148:;2149:;2149:10;2150:;2151:;2152:;2153:;2154:;2153:10;2154:10;2155:;2156:;2156:1\
    0;2157:;2158:;2159:;2159:10"
/-- The recorded number of reversed routes for row 071. -/
def RouteRow071Reversals : ℕ := 72022821982699392

/-- The route validity condition for a column of row 071. -/
abbrev RouteRow071Check (j : Fin 87) : Prop :=
  let route := (RouteRow071[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow071Reversals j.val == 1)
    (71, 71 + j.val) = true

theorem RouteRow071OK : ∀ j : Fin 87, RouteRow071Check j :=
  Scan338345.checkRow (w := 87) RouteRow071 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow071Reversals j == 1)
    (71, 71 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 072. -/
def RouteRow072 : Array (Route 2) := doubleRoutes% "2160:;2161:;2162:;2163:;2162:10;2163:10;831:0;\
    957:0;831:01;957:01;630:0;709:0;1329:0;1390:0;1077:0;1191:0;1077:01;1191:01;1266:0;1535:0;1535\
    :01;1449:0;1599:0;1782:0;1676:0;1676:01;1735:0;1831:1;1897:1;1847:0;1980:1;1937:1;2039:1;1992:\
    0;2049:0;2092:1;2137:1;2100:0;2164:;2165:;2166:;2167:;2168:;2169:;1897:00;1831:00;1847:01;1980\
    :00;1992:01;1937:00;2039:00;2049:01;2137:00;2092:00;2100:01;2164:00;2165:10;2168:10;2166:10;21\
    67:10;2169:10;2170:;2170:10;2171:;2172:;2173:;2174:;2173:10;2174:10;2175:;2176:;2176:10;2177:;\
    2178:;2179:;2180:;2181:;2180:10;2181:10;2182:;2183:;2183:10;2184:;2185:;2186:;2186:10"
/-- The recorded number of reversed routes for row 072. -/
def RouteRow072Reversals : ℕ := 72040276729790400

/-- The route validity condition for a column of row 072. -/
abbrev RouteRow072Check (j : Fin 86) : Prop :=
  let route := (RouteRow072[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow072Reversals j.val == 1)
    (72, 72 + j.val) = true

theorem RouteRow072OK : ∀ j : Fin 86, RouteRow072Check j :=
  Scan338345.checkRow (w := 86) RouteRow072 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow072Reversals j == 1)
    (72, 72 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 073. -/
def RouteRow073 : Array (Route 2) := doubleRoutes% "2187:;2188:;2189:;2188:10;2189:10;834:0;96\
    0:0;834:01;960:01;632:0;711:0;1331:0;1392:0;1080:0;1194:0;1080:01;1194:01;1268:0;1538:0;15\
    38:01;1451:0;1601:0;1784:0;1679:0;1679:01;1737:0;1833:1;1899:1;1850:0;1982:1;1939:1;2041:1\
    \x3b1995:0;2052:0;2094:1;2139:1;2103:0;2166:1;2190:;2191:;2192:;2193:;2194:;1899:00;1833:0\
    0;1850:01;1982:00;1995:01;1939:00;2041:00;2052:01;2139:00;2094:00;2103:01;2166:00;2190:10;\
    2193:10;2191:00;2192:10;2194:10;2195:;2195:10;2196:;2197:;2198:;2199:;2198:10;2199:10;2200\
    :;2201:;2201:10;2202:;2203:;2204:;2205:;2206:;2205:10;2206:10;2207:;2208:;2208:10;2209:;22\
    10:;2211:;2211:10"
/-- The recorded number of reversed routes for row 073. -/
def RouteRow073Reversals : ℕ := 180135463879704544

/-- The route validity condition for a column of row 073. -/
abbrev RouteRow073Check (j : Fin 85) : Prop :=
  let route := (RouteRow073[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow073Reversals j.val == 1)
    (73, 73 + j.val) = true

theorem RouteRow073OK : ∀ j : Fin 85, RouteRow073Check j :=
  Scan338345.checkRow (w := 85) RouteRow073 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow073Reversals j == 1)
    (73, 73 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 074. -/
def RouteRow074 : Array (Route 2) := doubleRoutes% "2212:;2213:;2214:;2215:;832:0;958:0;833:01;959\
    :01;631:0;710:0;1330:0;1391:0;1078:0;1192:0;1079:01;1193:01;1267:0;1536:0;1537:01;1450:0;1600:\
    0;1783:0;1677:0;1678:01;1736:0;1832:1;1898:1;1848:0;1981:1;1938:1;2040:1;1993:0;2050:0;2093:1;\
    2138:1;2101:0;2165:1;2216:;2190:1;2217:;2218:;2219:;1901:00;1835:00;1849:01;1984:00;1994:01;19\
    41:00;2043:00;2051:01;2141:00;2096:00;2102:01;2168:00;2218:00;2220:;2193:00;2221:;2222:;2223:;\
    2224:;2225:;2226:;2227:;2228:;2229:;2230:;2231:;2232:;2233:;2234:;2235:;2236:;2237:;2238:;2239\
    :;2240:;2241:;2242:;2243:;2244:;2245:;2246:;2247:"
/-- The recorded number of reversed routes for row 074. -/
def RouteRow074Reversals : ℕ := 108082405327241200

/-- The route validity condition for a column of row 074. -/
abbrev RouteRow074Check (j : Fin 84) : Prop :=
  let route := (RouteRow074[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow074Reversals j.val == 1)
    (74, 74 + j.val) = true

theorem RouteRow074OK : ∀ j : Fin 84, RouteRow074Check j :=
  Scan338345.checkRow (w := 84) RouteRow074 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow074Reversals j == 1)
    (74, 74 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The flag-action routes for row index 075. -/
def RouteRow075 : Array (Route 2) := doubleRoutes% "2248:;2215:10;2249:;835:0;961:0;836:01;962:01;\
    633:0;712:0;1332:0;1393:0;1081:0;1195:0;1082:01;1196:01;1269:0;1539:0;1540:01;1452:0;1602:0;17\
    85:0;1680:0;1681:01;1738:0;1834:1;1900:1;1851:0;1983:1;1940:1;2042:1;1996:0;2053:0;2095:1;2140\
    :1;2104:0;2167:1;2217:1;2192:1;2250:;2221:0;2251:;1902:00;1836:00;1852:01;1985:00;1997:01;1942\
    :00;2044:00;2054:01;2142:00;2097:00;2105:01;2169:00;2219:00;2222:01;2194:00;2251:00;2252:;2253\
    :;2254:;2255:;2256:;2257:;2258:;2259:;2260:;2261:;2262:;2263:;2264:;2265:;2266:;2267:;2268:;22\
    69:;2270:;2271:;2272:;2273:;2274:;2275:;2276:;2277:"
/-- The recorded number of reversed routes for row 075. -/
def RouteRow075Reversals : ℕ := 144113813686321146

/-- The route validity condition for a column of row 075. -/
abbrev RouteRow075Check (j : Fin 83) : Prop :=
  let route := (RouteRow075[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow075Reversals j.val == 1)
    (75, 75 + j.val) = true

theorem RouteRow075OK : ∀ j : Fin 83, RouteRow075Check j :=
  Scan338345.checkRow (w := 83) RouteRow075 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow075Reversals j == 1)
    (75, 75 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 133. -/
def RouteRow133 : Array (Route 2) := doubleRoutes% "2278:;2279:;2279:0;2280:;2280:1;2281:;2282:;22\
    83:;2283:1;2284:;2285:;2285:1;2286:;2287:;2287:1;2288:;2289:;2290:;2290:1;2291:;2292:;2292:1;2\
    293:;2293:1;2294:"
/-- The recorded number of reversed routes for row 133. -/
def RouteRow133Reversals : ℕ := 4

/-- The route validity condition for a column of row 133. -/
abbrev RouteRow133Check (j : Fin 25) : Prop :=
  let route := (RouteRow133[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow133Reversals j.val == 1)
    (133, 133 + j.val) = true

theorem RouteRow133OK : ∀ j : Fin 25, RouteRow133Check j :=
  Scan338345.checkRow (w := 25) RouteRow133 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow133Reversals j == 1)
    (133, 133 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 136. -/
def RouteRow136 : Array (Route 2) := doubleRoutes% "2295:;2296:;2297:;2296:00;2297:10;2298:;2299:;\
    2299:10;2300:;2301:;2302:;2303:;2304:;2303:10;2304:10;2305:;2306:;2306:10;2307:;2308:;2309:;23\
    09:10"
/-- The recorded number of reversed routes for row 136. -/
def RouteRow136Reversals : ℕ := 8

/-- The route validity condition for a column of row 136. -/
abbrev RouteRow136Check (j : Fin 22) : Prop :=
  let route := (RouteRow136[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow136Reversals j.val == 1)
    (136, 136 + j.val) = true

theorem RouteRow136OK : ∀ j : Fin 22, RouteRow136Check j :=
  Scan338345.checkRow (w := 22) RouteRow136 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow136Reversals j == 1)
    (136, 136 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 138. -/
def RouteRow138 : Array (Route 2) := doubleRoutes% "2310:;2298:00;2311:;2311:0;2312:;2313:;2313:1;\
    2314:;2315:;2315:1;2316:;2317:;2318:;2318:1;2319:;2320:;2320:1;2321:;2321:1;2322:"
/-- The recorded number of reversed routes for row 138. -/
def RouteRow138Reversals : ℕ := 10

/-- The route validity condition for a column of row 138. -/
abbrev RouteRow138Check (j : Fin 20) : Prop :=
  let route := (RouteRow138[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow138Reversals j.val == 1)
    (138, 138 + j.val) = true

theorem RouteRow138OK : ∀ j : Fin 20, RouteRow138Check j :=
  Scan338345.checkRow (w := 20) RouteRow138 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow138Reversals j == 1)
    (138, 138 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The flag-action routes for row index 142. -/
def RouteRow142 : Array (Route 2) := doubleRoutes% "2323:;2324:;2324:0;2325:;2326:;2326:1;2327:;23\
    28:;2329:;2329:1;2330:;2331:;2331:1;2332:;2332:1;2333:"
/-- The recorded number of reversed routes for row 142. -/
def RouteRow142Reversals : ℕ := 4

/-- The route validity condition for a column of row 142. -/
abbrev RouteRow142Check (j : Fin 16) : Prop :=
  let route := (RouteRow142[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow142Reversals j.val == 1)
    (142, 142 + j.val) = true

theorem RouteRow142OK : ∀ j : Fin 16, RouteRow142Check j :=
  Scan338345.checkRow (w := 16) RouteRow142 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow142Reversals j == 1)
    (142, 142 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 145. -/
def RouteRow145 : Array (Route 2) := doubleRoutes% "2334:;2335:;2335:0;2336:;2335:00;2336:00;2336:\
    0;2337:;2337:00;2337:0;2338:;2338:0;2338:00"
/-- The recorded number of reversed routes for row 145. -/
def RouteRow145Reversals : ℕ := 0

/-- The route validity condition for a column of row 145. -/
abbrev RouteRow145Check (j : Fin 13) : Prop :=
  let route := (RouteRow145[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow145Reversals j.val == 1)
    (145, 145 + j.val) = true

theorem RouteRow145OK : ∀ j : Fin 13, RouteRow145Check j :=
  Scan338345.checkRow (w := 13) RouteRow145 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow145Reversals j == 1)
    (145, 145 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 146. -/
def RouteRow146 : Array (Route 2) := doubleRoutes% "2339:;2340:;2341:;2340:00;2341:10;2342:;2343:;\
    2343:10;2344:;2345:;2346:;2346:10"
/-- The recorded number of reversed routes for row 146. -/
def RouteRow146Reversals : ℕ := 8

/-- The route validity condition for a column of row 146. -/
abbrev RouteRow146Check (j : Fin 12) : Prop :=
  let route := (RouteRow146[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow146Reversals j.val == 1)
    (146, 146 + j.val) = true

theorem RouteRow146OK : ∀ j : Fin 12, RouteRow146Check j :=
  Scan338345.checkRow (w := 12) RouteRow146 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow146Reversals j == 1)
    (146, 146 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 148. -/
def RouteRow148 : Array (Route 2) := doubleRoutes% "2347:;2342:00;2348:;2348:0;2349:;2350:;2350:1;\
    2351:;2351:1;2352:"
/-- The recorded number of reversed routes for row 148. -/
def RouteRow148Reversals : ℕ := 10

/-- The route validity condition for a column of row 148. -/
abbrev RouteRow148Check (j : Fin 10) : Prop :=
  let route := (RouteRow148[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow148Reversals j.val == 1)
    (148, 148 + j.val) = true

theorem RouteRow148OK : ∀ j : Fin 10, RouteRow148Check j :=
  Scan338345.checkRow (w := 10) RouteRow148 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow148Reversals j == 1)
    (148, 148 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

/-- The flag-action routes for row index 152. -/
def RouteRow152 : Array (Route 2) := doubleRoutes% "2353:;2354:;2354:0;2355:;2355:1;2356:"
/-- The recorded number of reversed routes for row 152. -/
def RouteRow152Reversals : ℕ := 4

/-- The route validity condition for a column of row 152. -/
abbrev RouteRow152Check (j : Fin 6) : Prop :=
  let route := (RouteRow152[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow152Reversals j.val == 1)
    (152, 152 + j.val) = true

theorem RouteRow152OK : ∀ j : Fin 6, RouteRow152Check j :=
  Scan338345.checkRow (w := 6) RouteRow152 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow152Reversals j == 1)
    (152, 152 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 155. -/
def RouteRow155 : Array (Route 2) := doubleRoutes% "2357:;2358:;2358:00"
/-- The recorded number of reversed routes for row 155. -/
def RouteRow155Reversals : ℕ := 4

/-- The route validity condition for a column of row 155. -/
abbrev RouteRow155Check (j : Fin 3) : Prop :=
  let route := (RouteRow155[j.val]?).getD default
  numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow155Reversals j.val == 1)
    (155, 155 + j.val) = true

theorem RouteRow155OK : ∀ j : Fin 3, RouteRow155Check j :=
  Scan338345.checkRow (w := 3) RouteRow155 (fun j route =>
    numericPackedEitherRouteOK 158 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow155Reversals j == 1)
    (155, 155 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block340
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block340 -/
section
/- EN.Certificate.ReplayFlagActions.Block340.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block340



open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 158) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 158) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 0, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 158 := @Nat.sub_lt_sub_right j.val 158 0 h j.isLt
  let k : Fin 158 := ⟨j.val - 0, hj⟩
  have he : 0 + (j.val - 0) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow000OK k
  unfold RouteRow000Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow000[j.val - 0]?.getD default)
    (packedImage 1 RouteRow000Reversals (j.val - 0) == 1)
    (blockIndex 0, j) (by
      simpa only [flagsSize, blockIndex_value 0 (by decide)] using hk)
theorem RouteRow003Valid (j : Fin 158) (h : 3 ≤ j.val) :
    let route := (RouteRow003[j.val - 3]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 3, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 3 < 155 := @Nat.sub_lt_sub_right j.val 158 3 h j.isLt
  let k : Fin 155 := ⟨j.val - 3, hj⟩
  have he : 3 + (j.val - 3) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow003OK k
  unfold RouteRow003Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow003[j.val - 3]?.getD default)
    (packedImage 1 RouteRow003Reversals (j.val - 3) == 1)
    (blockIndex 3, j) (by
      simpa only [flagsSize, blockIndex_value 3 (by decide)] using hk)
theorem RouteRow006Valid (j : Fin 158) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 6, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 152 := @Nat.sub_lt_sub_right j.val 158 6 h j.isLt
  let k : Fin 152 := ⟨j.val - 6, hj⟩
  have he : 6 + (j.val - 6) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow006[j.val - 6]?.getD default)
    (packedImage 1 RouteRow006Reversals (j.val - 6) == 1)
    (blockIndex 6, j) (by
      simpa only [flagsSize, blockIndex_value 6 (by decide)] using hk)
theorem RouteRow007Valid (j : Fin 158) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 7, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 151 := @Nat.sub_lt_sub_right j.val 158 7 h j.isLt
  let k : Fin 151 := ⟨j.val - 7, hj⟩
  have he : 7 + (j.val - 7) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow007[j.val - 7]?.getD default)
    (packedImage 1 RouteRow007Reversals (j.val - 7) == 1)
    (blockIndex 7, j) (by
      simpa only [flagsSize, blockIndex_value 7 (by decide)] using hk)
theorem RouteRow012Valid (j : Fin 158) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 12, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 146 := @Nat.sub_lt_sub_right j.val 158 12 h j.isLt
  let k : Fin 146 := ⟨j.val - 12, hj⟩
  have he : 12 + (j.val - 12) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow012OK k
  unfold RouteRow012Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow012[j.val - 12]?.getD default)
    (packedImage 1 RouteRow012Reversals (j.val - 12) == 1)
    (blockIndex 12, j) (by
      simpa only [flagsSize, blockIndex_value 12 (by decide)] using hk)
theorem RouteRow013Valid (j : Fin 158) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 13, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 145 := @Nat.sub_lt_sub_right j.val 158 13 h j.isLt
  let k : Fin 145 := ⟨j.val - 13, hj⟩
  have he : 13 + (j.val - 13) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow013OK k
  unfold RouteRow013Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow013[j.val - 13]?.getD default)
    (packedImage 1 RouteRow013Reversals (j.val - 13) == 1)
    (blockIndex 13, j) (by
      simpa only [flagsSize, blockIndex_value 13 (by decide)] using hk)
theorem RouteRow014Valid (j : Fin 158) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 14, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 144 := @Nat.sub_lt_sub_right j.val 158 14 h j.isLt
  let k : Fin 144 := ⟨j.val - 14, hj⟩
  have he : 14 + (j.val - 14) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow014OK k
  unfold RouteRow014Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow014[j.val - 14]?.getD default)
    (packedImage 1 RouteRow014Reversals (j.val - 14) == 1)
    (blockIndex 14, j) (by
      simpa only [flagsSize, blockIndex_value 14 (by decide)] using hk)
theorem RouteRow019Valid (j : Fin 158) (h : 19 ≤ j.val) :
    let route := (RouteRow019[j.val - 19]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 19, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 19 < 139 := @Nat.sub_lt_sub_right j.val 158 19 h j.isLt
  let k : Fin 139 := ⟨j.val - 19, hj⟩
  have he : 19 + (j.val - 19) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow019OK k
  unfold RouteRow019Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow019[j.val - 19]?.getD default)
    (packedImage 1 RouteRow019Reversals (j.val - 19) == 1)
    (blockIndex 19, j) (by
      simpa only [flagsSize, blockIndex_value 19 (by decide)] using hk)
theorem RouteRow020Valid (j : Fin 158) (h : 20 ≤ j.val) :
    let route := (RouteRow020[j.val - 20]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 20, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 20 < 138 := @Nat.sub_lt_sub_right j.val 158 20 h j.isLt
  let k : Fin 138 := ⟨j.val - 20, hj⟩
  have he : 20 + (j.val - 20) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow020OK k
  unfold RouteRow020Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow020[j.val - 20]?.getD default)
    (packedImage 1 RouteRow020Reversals (j.val - 20) == 1)
    (blockIndex 20, j) (by
      simpa only [flagsSize, blockIndex_value 20 (by decide)] using hk)
theorem RouteRow021Valid (j : Fin 158) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 21, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 137 := @Nat.sub_lt_sub_right j.val 158 21 h j.isLt
  let k : Fin 137 := ⟨j.val - 21, hj⟩
  have he : 21 + (j.val - 21) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow021OK k
  unfold RouteRow021Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow021[j.val - 21]?.getD default)
    (packedImage 1 RouteRow021Reversals (j.val - 21) == 1)
    (blockIndex 21, j) (by
      simpa only [flagsSize, blockIndex_value 21 (by decide)] using hk)
theorem RouteRow022Valid (j : Fin 158) (h : 22 ≤ j.val) :
    let route := (RouteRow022[j.val - 22]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 22, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 22 < 136 := @Nat.sub_lt_sub_right j.val 158 22 h j.isLt
  let k : Fin 136 := ⟨j.val - 22, hj⟩
  have he : 22 + (j.val - 22) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow022OK k
  unfold RouteRow022Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow022[j.val - 22]?.getD default)
    (packedImage 1 RouteRow022Reversals (j.val - 22) == 1)
    (blockIndex 22, j) (by
      simpa only [flagsSize, blockIndex_value 22 (by decide)] using hk)
theorem RouteRow025Valid (j : Fin 158) (h : 25 ≤ j.val) :
    let route := (RouteRow025[j.val - 25]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 25, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 25 < 133 := @Nat.sub_lt_sub_right j.val 158 25 h j.isLt
  let k : Fin 133 := ⟨j.val - 25, hj⟩
  have he : 25 + (j.val - 25) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow025OK k
  unfold RouteRow025Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow025[j.val - 25]?.getD default)
    (packedImage 1 RouteRow025Reversals (j.val - 25) == 1)
    (blockIndex 25, j) (by
      simpa only [flagsSize, blockIndex_value 25 (by decide)] using hk)
theorem RouteRow026Valid (j : Fin 158) (h : 26 ≤ j.val) :
    let route := (RouteRow026[j.val - 26]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 26, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 26 < 132 := @Nat.sub_lt_sub_right j.val 158 26 h j.isLt
  let k : Fin 132 := ⟨j.val - 26, hj⟩
  have he : 26 + (j.val - 26) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow026OK k
  unfold RouteRow026Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow026[j.val - 26]?.getD default)
    (packedImage 1 RouteRow026Reversals (j.val - 26) == 1)
    (blockIndex 26, j) (by
      simpa only [flagsSize, blockIndex_value 26 (by decide)] using hk)
theorem RouteRow029Valid (j : Fin 158) (h : 29 ≤ j.val) :
    let route := (RouteRow029[j.val - 29]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 29, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 29 < 129 := @Nat.sub_lt_sub_right j.val 158 29 h j.isLt
  let k : Fin 129 := ⟨j.val - 29, hj⟩
  have he : 29 + (j.val - 29) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow029OK k
  unfold RouteRow029Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow029[j.val - 29]?.getD default)
    (packedImage 1 RouteRow029Reversals (j.val - 29) == 1)
    (blockIndex 29, j) (by
      simpa only [flagsSize, blockIndex_value 29 (by decide)] using hk)
theorem RouteRow030Valid (j : Fin 158) (h : 30 ≤ j.val) :
    let route := (RouteRow030[j.val - 30]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 30, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 30 < 128 := @Nat.sub_lt_sub_right j.val 158 30 h j.isLt
  let k : Fin 128 := ⟨j.val - 30, hj⟩
  have he : 30 + (j.val - 30) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow030OK k
  unfold RouteRow030Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow030[j.val - 30]?.getD default)
    (packedImage 1 RouteRow030Reversals (j.val - 30) == 1)
    (blockIndex 30, j) (by
      simpa only [flagsSize, blockIndex_value 30 (by decide)] using hk)
theorem RouteRow031Valid (j : Fin 158) (h : 31 ≤ j.val) :
    let route := (RouteRow031[j.val - 31]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 31, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 31 < 127 := @Nat.sub_lt_sub_right j.val 158 31 h j.isLt
  let k : Fin 127 := ⟨j.val - 31, hj⟩
  have he : 31 + (j.val - 31) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow031OK k
  unfold RouteRow031Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow031[j.val - 31]?.getD default)
    (packedImage 1 RouteRow031Reversals (j.val - 31) == 1)
    (blockIndex 31, j) (by
      simpa only [flagsSize, blockIndex_value 31 (by decide)] using hk)
theorem RouteRow032Valid (j : Fin 158) (h : 32 ≤ j.val) :
    let route := (RouteRow032[j.val - 32]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 32, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 32 < 126 := @Nat.sub_lt_sub_right j.val 158 32 h j.isLt
  let k : Fin 126 := ⟨j.val - 32, hj⟩
  have he : 32 + (j.val - 32) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow032OK k
  unfold RouteRow032Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow032[j.val - 32]?.getD default)
    (packedImage 1 RouteRow032Reversals (j.val - 32) == 1)
    (blockIndex 32, j) (by
      simpa only [flagsSize, blockIndex_value 32 (by decide)] using hk)
theorem RouteRow033Valid (j : Fin 158) (h : 33 ≤ j.val) :
    let route := (RouteRow033[j.val - 33]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 33, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 33 < 125 := @Nat.sub_lt_sub_right j.val 158 33 h j.isLt
  let k : Fin 125 := ⟨j.val - 33, hj⟩
  have he : 33 + (j.val - 33) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow033OK k
  unfold RouteRow033Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow033[j.val - 33]?.getD default)
    (packedImage 1 RouteRow033Reversals (j.val - 33) == 1)
    (blockIndex 33, j) (by
      simpa only [flagsSize, blockIndex_value 33 (by decide)] using hk)
theorem RouteRow035Valid (j : Fin 158) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 35, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 123 := @Nat.sub_lt_sub_right j.val 158 35 h j.isLt
  let k : Fin 123 := ⟨j.val - 35, hj⟩
  have he : 35 + (j.val - 35) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow035OK k
  unfold RouteRow035Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow035[j.val - 35]?.getD default)
    (packedImage 1 RouteRow035Reversals (j.val - 35) == 1)
    (blockIndex 35, j) (by
      simpa only [flagsSize, blockIndex_value 35 (by decide)] using hk)
theorem RouteRow036Valid (j : Fin 158) (h : 36 ≤ j.val) :
    let route := (RouteRow036[j.val - 36]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 36, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 36 < 122 := @Nat.sub_lt_sub_right j.val 158 36 h j.isLt
  let k : Fin 122 := ⟨j.val - 36, hj⟩
  have he : 36 + (j.val - 36) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow036OK k
  unfold RouteRow036Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow036[j.val - 36]?.getD default)
    (packedImage 1 RouteRow036Reversals (j.val - 36) == 1)
    (blockIndex 36, j) (by
      simpa only [flagsSize, blockIndex_value 36 (by decide)] using hk)
theorem RouteRow038Valid (j : Fin 158) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 38, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 120 := @Nat.sub_lt_sub_right j.val 158 38 h j.isLt
  let k : Fin 120 := ⟨j.val - 38, hj⟩
  have he : 38 + (j.val - 38) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow038OK k
  unfold RouteRow038Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow038[j.val - 38]?.getD default)
    (packedImage 1 RouteRow038Reversals (j.val - 38) == 1)
    (blockIndex 38, j) (by
      simpa only [flagsSize, blockIndex_value 38 (by decide)] using hk)
theorem RouteRow039Valid (j : Fin 158) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 39, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 119 := @Nat.sub_lt_sub_right j.val 158 39 h j.isLt
  let k : Fin 119 := ⟨j.val - 39, hj⟩
  have he : 39 + (j.val - 39) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow039OK k
  unfold RouteRow039Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow039[j.val - 39]?.getD default)
    (packedImage 1 RouteRow039Reversals (j.val - 39) == 1)
    (blockIndex 39, j) (by
      simpa only [flagsSize, blockIndex_value 39 (by decide)] using hk)
theorem RouteRow061Valid (j : Fin 158) (h : 61 ≤ j.val) :
    let route := (RouteRow061[j.val - 61]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 61, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 61 < 97 := @Nat.sub_lt_sub_right j.val 158 61 h j.isLt
  let k : Fin 97 := ⟨j.val - 61, hj⟩
  have he : 61 + (j.val - 61) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow061OK k
  unfold RouteRow061Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow061[j.val - 61]?.getD default)
    (packedImage 1 RouteRow061Reversals (j.val - 61) == 1)
    (blockIndex 61, j) (by
      simpa only [flagsSize, blockIndex_value 61 (by decide)] using hk)
theorem RouteRow063Valid (j : Fin 158) (h : 63 ≤ j.val) :
    let route := (RouteRow063[j.val - 63]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 63, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 63 < 95 := @Nat.sub_lt_sub_right j.val 158 63 h j.isLt
  let k : Fin 95 := ⟨j.val - 63, hj⟩
  have he : 63 + (j.val - 63) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow063OK k
  unfold RouteRow063Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow063[j.val - 63]?.getD default)
    (packedImage 1 RouteRow063Reversals (j.val - 63) == 1)
    (blockIndex 63, j) (by
      simpa only [flagsSize, blockIndex_value 63 (by decide)] using hk)
theorem RouteRow064Valid (j : Fin 158) (h : 64 ≤ j.val) :
    let route := (RouteRow064[j.val - 64]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 64, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 64 < 94 := @Nat.sub_lt_sub_right j.val 158 64 h j.isLt
  let k : Fin 94 := ⟨j.val - 64, hj⟩
  have he : 64 + (j.val - 64) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow064OK k
  unfold RouteRow064Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow064[j.val - 64]?.getD default)
    (packedImage 1 RouteRow064Reversals (j.val - 64) == 1)
    (blockIndex 64, j) (by
      simpa only [flagsSize, blockIndex_value 64 (by decide)] using hk)
theorem RouteRow065Valid (j : Fin 158) (h : 65 ≤ j.val) :
    let route := (RouteRow065[j.val - 65]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 65, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 65 < 93 := @Nat.sub_lt_sub_right j.val 158 65 h j.isLt
  let k : Fin 93 := ⟨j.val - 65, hj⟩
  have he : 65 + (j.val - 65) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow065OK k
  unfold RouteRow065Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow065[j.val - 65]?.getD default)
    (packedImage 1 RouteRow065Reversals (j.val - 65) == 1)
    (blockIndex 65, j) (by
      simpa only [flagsSize, blockIndex_value 65 (by decide)] using hk)
theorem RouteRow066Valid (j : Fin 158) (h : 66 ≤ j.val) :
    let route := (RouteRow066[j.val - 66]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 66, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 66 < 92 := @Nat.sub_lt_sub_right j.val 158 66 h j.isLt
  let k : Fin 92 := ⟨j.val - 66, hj⟩
  have he : 66 + (j.val - 66) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow066OK k
  unfold RouteRow066Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow066[j.val - 66]?.getD default)
    (packedImage 1 RouteRow066Reversals (j.val - 66) == 1)
    (blockIndex 66, j) (by
      simpa only [flagsSize, blockIndex_value 66 (by decide)] using hk)
theorem RouteRow069Valid (j : Fin 158) (h : 69 ≤ j.val) :
    let route := (RouteRow069[j.val - 69]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 69, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 69 < 89 := @Nat.sub_lt_sub_right j.val 158 69 h j.isLt
  let k : Fin 89 := ⟨j.val - 69, hj⟩
  have he : 69 + (j.val - 69) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow069OK k
  unfold RouteRow069Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow069[j.val - 69]?.getD default)
    (packedImage 1 RouteRow069Reversals (j.val - 69) == 1)
    (blockIndex 69, j) (by
      simpa only [flagsSize, blockIndex_value 69 (by decide)] using hk)
theorem RouteRow071Valid (j : Fin 158) (h : 71 ≤ j.val) :
    let route := (RouteRow071[j.val - 71]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 71, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 71 < 87 := @Nat.sub_lt_sub_right j.val 158 71 h j.isLt
  let k : Fin 87 := ⟨j.val - 71, hj⟩
  have he : 71 + (j.val - 71) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow071OK k
  unfold RouteRow071Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow071[j.val - 71]?.getD default)
    (packedImage 1 RouteRow071Reversals (j.val - 71) == 1)
    (blockIndex 71, j) (by
      simpa only [flagsSize, blockIndex_value 71 (by decide)] using hk)
theorem RouteRow072Valid (j : Fin 158) (h : 72 ≤ j.val) :
    let route := (RouteRow072[j.val - 72]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 72, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 72 < 86 := @Nat.sub_lt_sub_right j.val 158 72 h j.isLt
  let k : Fin 86 := ⟨j.val - 72, hj⟩
  have he : 72 + (j.val - 72) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow072OK k
  unfold RouteRow072Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow072[j.val - 72]?.getD default)
    (packedImage 1 RouteRow072Reversals (j.val - 72) == 1)
    (blockIndex 72, j) (by
      simpa only [flagsSize, blockIndex_value 72 (by decide)] using hk)
theorem RouteRow073Valid (j : Fin 158) (h : 73 ≤ j.val) :
    let route := (RouteRow073[j.val - 73]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 73, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 73 < 85 := @Nat.sub_lt_sub_right j.val 158 73 h j.isLt
  let k : Fin 85 := ⟨j.val - 73, hj⟩
  have he : 73 + (j.val - 73) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow073OK k
  unfold RouteRow073Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow073[j.val - 73]?.getD default)
    (packedImage 1 RouteRow073Reversals (j.val - 73) == 1)
    (blockIndex 73, j) (by
      simpa only [flagsSize, blockIndex_value 73 (by decide)] using hk)
theorem RouteRow074Valid (j : Fin 158) (h : 74 ≤ j.val) :
    let route := (RouteRow074[j.val - 74]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 74, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 74 < 84 := @Nat.sub_lt_sub_right j.val 158 74 h j.isLt
  let k : Fin 84 := ⟨j.val - 74, hj⟩
  have he : 74 + (j.val - 74) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow074OK k
  unfold RouteRow074Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow074[j.val - 74]?.getD default)
    (packedImage 1 RouteRow074Reversals (j.val - 74) == 1)
    (blockIndex 74, j) (by
      simpa only [flagsSize, blockIndex_value 74 (by decide)] using hk)
theorem RouteRow075Valid (j : Fin 158) (h : 75 ≤ j.val) :
    let route := (RouteRow075[j.val - 75]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 75, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 75 < 83 := @Nat.sub_lt_sub_right j.val 158 75 h j.isLt
  let k : Fin 83 := ⟨j.val - 75, hj⟩
  have he : 75 + (j.val - 75) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow075OK k
  unfold RouteRow075Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow075[j.val - 75]?.getD default)
    (packedImage 1 RouteRow075Reversals (j.val - 75) == 1)
    (blockIndex 75, j) (by
      simpa only [flagsSize, blockIndex_value 75 (by decide)] using hk)
theorem RouteRow133Valid (j : Fin 158) (h : 133 ≤ j.val) :
    let route := (RouteRow133[j.val - 133]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 133, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 133 < 25 := @Nat.sub_lt_sub_right j.val 158 133 h j.isLt
  let k : Fin 25 := ⟨j.val - 133, hj⟩
  have he : 133 + (j.val - 133) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow133OK k
  unfold RouteRow133Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow133[j.val - 133]?.getD default)
    (packedImage 1 RouteRow133Reversals (j.val - 133) == 1)
    (blockIndex 133, j) (by
      simpa only [flagsSize, blockIndex_value 133 (by decide)] using hk)
theorem RouteRow136Valid (j : Fin 158) (h : 136 ≤ j.val) :
    let route := (RouteRow136[j.val - 136]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 136, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 136 < 22 := @Nat.sub_lt_sub_right j.val 158 136 h j.isLt
  let k : Fin 22 := ⟨j.val - 136, hj⟩
  have he : 136 + (j.val - 136) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow136OK k
  unfold RouteRow136Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow136[j.val - 136]?.getD default)
    (packedImage 1 RouteRow136Reversals (j.val - 136) == 1)
    (blockIndex 136, j) (by
      simpa only [flagsSize, blockIndex_value 136 (by decide)] using hk)
theorem RouteRow138Valid (j : Fin 158) (h : 138 ≤ j.val) :
    let route := (RouteRow138[j.val - 138]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 138, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 138 < 20 := @Nat.sub_lt_sub_right j.val 158 138 h j.isLt
  let k : Fin 20 := ⟨j.val - 138, hj⟩
  have he : 138 + (j.val - 138) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow138OK k
  unfold RouteRow138Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow138[j.val - 138]?.getD default)
    (packedImage 1 RouteRow138Reversals (j.val - 138) == 1)
    (blockIndex 138, j) (by
      simpa only [flagsSize, blockIndex_value 138 (by decide)] using hk)
theorem RouteRow142Valid (j : Fin 158) (h : 142 ≤ j.val) :
    let route := (RouteRow142[j.val - 142]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 142, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 142 < 16 := @Nat.sub_lt_sub_right j.val 158 142 h j.isLt
  let k : Fin 16 := ⟨j.val - 142, hj⟩
  have he : 142 + (j.val - 142) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow142OK k
  unfold RouteRow142Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow142[j.val - 142]?.getD default)
    (packedImage 1 RouteRow142Reversals (j.val - 142) == 1)
    (blockIndex 142, j) (by
      simpa only [flagsSize, blockIndex_value 142 (by decide)] using hk)
theorem RouteRow145Valid (j : Fin 158) (h : 145 ≤ j.val) :
    let route := (RouteRow145[j.val - 145]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 145, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 145 < 13 := @Nat.sub_lt_sub_right j.val 158 145 h j.isLt
  let k : Fin 13 := ⟨j.val - 145, hj⟩
  have he : 145 + (j.val - 145) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow145OK k
  unfold RouteRow145Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow145[j.val - 145]?.getD default)
    (packedImage 1 RouteRow145Reversals (j.val - 145) == 1)
    (blockIndex 145, j) (by
      simpa only [flagsSize, blockIndex_value 145 (by decide)] using hk)
theorem RouteRow146Valid (j : Fin 158) (h : 146 ≤ j.val) :
    let route := (RouteRow146[j.val - 146]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 146, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 146 < 12 := @Nat.sub_lt_sub_right j.val 158 146 h j.isLt
  let k : Fin 12 := ⟨j.val - 146, hj⟩
  have he : 146 + (j.val - 146) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow146OK k
  unfold RouteRow146Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow146[j.val - 146]?.getD default)
    (packedImage 1 RouteRow146Reversals (j.val - 146) == 1)
    (blockIndex 146, j) (by
      simpa only [flagsSize, blockIndex_value 146 (by decide)] using hk)
theorem RouteRow148Valid (j : Fin 158) (h : 148 ≤ j.val) :
    let route := (RouteRow148[j.val - 148]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 148, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 148 < 10 := @Nat.sub_lt_sub_right j.val 158 148 h j.isLt
  let k : Fin 10 := ⟨j.val - 148, hj⟩
  have he : 148 + (j.val - 148) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow148OK k
  unfold RouteRow148Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow148[j.val - 148]?.getD default)
    (packedImage 1 RouteRow148Reversals (j.val - 148) == 1)
    (blockIndex 148, j) (by
      simpa only [flagsSize, blockIndex_value 148 (by decide)] using hk)
theorem RouteRow152Valid (j : Fin 158) (h : 152 ≤ j.val) :
    let route := (RouteRow152[j.val - 152]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 152, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 152 < 6 := @Nat.sub_lt_sub_right j.val 158 152 h j.isLt
  let k : Fin 6 := ⟨j.val - 152, hj⟩
  have he : 152 + (j.val - 152) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow152OK k
  unfold RouteRow152Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow152[j.val - 152]?.getD default)
    (packedImage 1 RouteRow152Reversals (j.val - 152) == 1)
    (blockIndex 152, j) (by
      simpa only [flagsSize, blockIndex_value 152 (by decide)] using hk)
theorem RouteRow155Valid (j : Fin 158) (h : 155 ≤ j.val) :
    let route := (RouteRow155[j.val - 155]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 155, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 155 < 3 := @Nat.sub_lt_sub_right j.val 158 155 h j.isLt
  let k : Fin 3 := ⟨j.val - 155, hj⟩
  have he : 155 + (j.val - 155) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow155OK k
  unfold RouteRow155Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow155[j.val - 155]?.getD default)
    (packedImage 1 RouteRow155Reversals (j.val - 155) == 1)
    (blockIndex 155, j) (by
      simpa only [flagsSize, blockIndex_value 155 (by decide)] using hk)

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 158) : Fin 42 × List (Fin 2) :=
  (if i.val < 79 then (if i.val < 39 then (if i.val < 19 then (if i.val < 9 then (if i.val < 4
    then (if i.val < 2 then (if i.val < 1 then (0, []) else (0, [0, 0])) else (if i.val < 3 then
    (0, [0]) else (1, []))) else (if i.val < 6 then (if i.val < 5 then (1, [0]) else (1, [0, 0
    ])) else (if i.val < 7 then (2, []) else (if i.val < 8 then (3, []) else (2, [0, 0])))))
    else (if i.val < 14 then (if i.val < 11 then (if i.val < 10 then (3, [0, 0]) else (2, [0]))
    else (if i.val < 12 then (3, [0]) else (if i.val < 13 then (4, []) else (5, [])))) else (if
    i.val < 16 then (if i.val < 15 then (6, []) else (5, [0])) else (if i.val < 17 then (6, [0])
    else (if i.val < 18 then (5, [0, 0]) else (6, [0, 0])))))) else (if i.val < 29 then (if
    i.val < 24 then (if i.val < 21 then (if i.val < 20 then (7, []) else (8, [])) else (if i.val
    < 22 then (9, []) else (if i.val < 23 then (10, []) else (9, [1])))) else (if i.val < 26
    then (if i.val < 25 then (10, [1]) else (11, [])) else (if i.val < 27 then (12, []) else (if
    i.val < 28 then (11, [1]) else (12, [1]))))) else (if i.val < 34 then (if i.val < 31 then
    (if i.val < 30 then (13, []) else (14, [])) else (if i.val < 32 then (15, []) else (if i.val
    < 33 then (16, []) else (17, [])))) else (if i.val < 36 then (if i.val < 35 then (17, [1])
    else (18, [])) else (if i.val < 37 then (19, []) else (if i.val < 38 then (19, [1]) else
    (20, []))))))) else (if i.val < 59 then (if i.val < 49 then (if i.val < 44 then (if i.val <
    41 then (if i.val < 40 then (21, []) else (9, [1, 0])) else (if i.val < 42 then (10, [1, 0])
    else (if i.val < 43 then (7, [0, 0]) else (8, [0, 0])))) else (if i.val < 46 then (if i.val
    < 45 then (9, [0, 0]) else (10, [0, 0])) else (if i.val < 47 then (11, [1, 0]) else (if
    i.val < 48 then (12, [1, 0]) else (14, [0, 0]))))) else (if i.val < 54 then (if i.val < 51
    then (if i.val < 50 then (15, [0, 0]) else (11, [0, 0])) else (if i.val < 52 then (12, [0, 0
    ]) else (if i.val < 53 then (13, [0, 0]) else (17, [1, 0])))) else (if i.val < 56 then (if
    i.val < 55 then (16, [0, 0]) else (17, [0, 0])) else (if i.val < 57 then (18, [0, 0]) else
    (if i.val < 58 then (19, [1, 0]) else (21, [0, 0])))))) else (if i.val < 69 then (if i.val <
    64 then (if i.val < 61 then (if i.val < 60 then (19, [0, 0]) else (20, [0, 0])) else (if
    i.val < 62 then (22, []) else (if i.val < 63 then (22, [1, 0]) else (23, [])))) else (if
    i.val < 66 then (if i.val < 65 then (24, []) else (25, [])) else (if i.val < 67 then (26, [
    ]) else (if i.val < 68 then (25, [1, 0]) else (26, [1, 0]))))) else (if i.val < 74 then (if
    i.val < 71 then (if i.val < 70 then (27, []) else (27, [1, 0])) else (if i.val < 72 then
    (28, []) else (if i.val < 73 then (29, []) else (30, [])))) else (if i.val < 76 then (if
    i.val < 75 then (31, []) else (32, [])) else (if i.val < 77 then (31, [1, 0]) else (if i.val
    < 78 then (32, [1, 0]) else (9, [0])))))))) else (if i.val < 118 then (if i.val < 98 then
    (if i.val < 88 then (if i.val < 83 then (if i.val < 81 then (if i.val < 80 then (10, [0])
    else (9, [0, 1])) else (if i.val < 82 then (10, [0, 1]) else (7, [0]))) else (if i.val < 85
    then (if i.val < 84 then (8, [0]) else (14, [0])) else (if i.val < 86 then (15, [0]) else
    (if i.val < 87 then (11, [0]) else (12, [0]))))) else (if i.val < 93 then (if i.val < 90
    then (if i.val < 89 then (11, [0, 1]) else (12, [0, 1])) else (if i.val < 91 then (13, [0])
    else (if i.val < 92 then (17, [0]) else (17, [0, 1])))) else (if i.val < 95 then (if i.val <
    94 then (16, [0]) else (18, [0])) else (if i.val < 96 then (21, [0]) else (if i.val < 97
    then (19, [0]) else (19, [0, 1])))))) else (if i.val < 108 then (if i.val < 103 then (if
    i.val < 100 then (if i.val < 99 then (20, [0]) else (22, [1])) else (if i.val < 101 then
    (23, [0]) else (if i.val < 102 then (22, [0]) else (25, [1])))) else (if i.val < 105 then
    (if i.val < 104 then (24, [0]) else (26, [1])) else (if i.val < 106 then (25, [0]) else (if
    i.val < 107 then (26, [0]) else (27, [1]))))) else (if i.val < 113 then (if i.val < 110 then
    (if i.val < 109 then (28, [0]) else (27, [0])) else (if i.val < 111 then (29, [0]) else (if
    i.val < 112 then (31, [1]) else (30, [0])))) else (if i.val < 115 then (if i.val < 114 then
    (32, [1]) else (31, [0])) else (if i.val < 116 then (32, [0]) else (if i.val < 117 then (23,
    [0, 0]) else (22, [0, 0]))))))) else (if i.val < 138 then (if i.val < 128 then (if i.val <
    123 then (if i.val < 120 then (if i.val < 119 then (22, [0, 1]) else (25, [0, 0])) else (if
    i.val < 121 then (25, [0, 1]) else (if i.val < 122 then (24, [0, 0]) else (26, [0, 0]))))
    else (if i.val < 125 then (if i.val < 124 then (26, [0, 1]) else (28, [0, 0])) else (if
    i.val < 126 then (27, [0, 0]) else (if i.val < 127 then (27, [0, 1]) else (29, [0, 0])))))
    else (if i.val < 133 then (if i.val < 130 then (if i.val < 129 then (31, [0, 0]) else (31, [
    0, 1])) else (if i.val < 131 then (30, [0, 0]) else (if i.val < 132 then (32, [0, 0]) else
    (32, [0, 1])))) else (if i.val < 135 then (if i.val < 134 then (33, []) else (33, [0, 0]))
    else (if i.val < 136 then (33, [0]) else (if i.val < 137 then (34, []) else (34, [0]))))))
    else (if i.val < 148 then (if i.val < 143 then (if i.val < 140 then (if i.val < 139 then
    (35, []) else (34, [0, 0])) else (if i.val < 141 then (35, [0, 0]) else (if i.val < 142 then
    (35, [0]) else (36, [])))) else (if i.val < 145 then (if i.val < 144 then (36, [0, 0]) else
    (36, [0])) else (if i.val < 146 then (37, []) else (if i.val < 147 then (38, []) else (38, [
    0]))))) else (if i.val < 153 then (if i.val < 150 then (if i.val < 149 then (39, []) else
    (38, [0, 0])) else (if i.val < 151 then (39, [0, 0]) else (if i.val < 152 then (39, [0])
    else (40, [])))) else (if i.val < 155 then (if i.val < 154 then (40, [0, 0]) else (40, [0]))
    else (if i.val < 156 then (41, []) else (if i.val < 157 then (41, [0]) else (41, [0, 0
    ])))))))))

/-- The base flag positions from which row routes begin. -/
def bases (i : Fin 42) : Fin 158 :=
  (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1
    then blockIndex 0 else blockIndex 3) else (if i.val < 3 then blockIndex 6 else (if i.val < 4
    then blockIndex 7 else blockIndex 12))) else (if i.val < 7 then (if i.val < 6 then
    blockIndex 13 else blockIndex 14) else (if i.val < 8 then blockIndex 19 else (if i.val < 9
    then blockIndex 20 else blockIndex 21)))) else (if i.val < 15 then (if i.val < 12 then (if
    i.val < 11 then blockIndex 22 else blockIndex 25) else (if i.val < 13 then blockIndex 26
    else (if i.val < 14 then blockIndex 29 else blockIndex 30))) else (if i.val < 18 then (if
    i.val < 16 then blockIndex 31 else (if i.val < 17 then blockIndex 32 else blockIndex 33))
    else (if i.val < 19 then blockIndex 35 else (if i.val < 20 then blockIndex 36 else
    blockIndex 38))))) else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if
    i.val < 22 then blockIndex 39 else blockIndex 61) else (if i.val < 24 then blockIndex 63
    else (if i.val < 25 then blockIndex 64 else blockIndex 65))) else (if i.val < 28 then (if
    i.val < 27 then blockIndex 66 else blockIndex 69) else (if i.val < 29 then blockIndex 71
    else (if i.val < 30 then blockIndex 72 else blockIndex 73)))) else (if i.val < 36 then (if
    i.val < 33 then (if i.val < 32 then blockIndex 74 else blockIndex 75) else (if i.val < 34
    then blockIndex 133 else (if i.val < 35 then blockIndex 136 else blockIndex 138))) else (if
    i.val < 39 then (if i.val < 37 then blockIndex 142 else (if i.val < 38 then blockIndex 145
    else blockIndex 146)) else (if i.val < 40 then blockIndex 148 else (if i.val < 41 then
    blockIndex 152 else blockIndex 155))))))

/-- The base flag position of the selected flag's row route. -/
def firstBase (i : Fin 158) : Fin 158 := bases (firstRoute i).1

/-- The validity condition for the selected row route's first flag. -/
abbrev firstClassCheck (i : Fin 158) : Prop :=
  (run actions (firstRoute i).2 (i, i)).1.val = (firstBase i).val ∧ firstBase i ≤ i ∧
    ∀ g, firstBase (replayFinImage (actions g).images i) = firstBase i

theorem firstClassPart0 : ∀ i : Fin (indexSliceWidth 158 (0 : Fin ((158 + 15) / 16))),
    firstClassCheck (indexFromSlice (0 : Fin ((158 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart1 : ∀ i : Fin (indexSliceWidth 158 (1 : Fin ((158 + 15) / 16))),
    firstClassCheck (indexFromSlice (1 : Fin ((158 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart2 : ∀ i : Fin (indexSliceWidth 158 (2 : Fin ((158 + 15) / 16))),
    firstClassCheck (indexFromSlice (2 : Fin ((158 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart3 : ∀ i : Fin (indexSliceWidth 158 (3 : Fin ((158 + 15) / 16))),
    firstClassCheck (indexFromSlice (3 : Fin ((158 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart4 : ∀ i : Fin (indexSliceWidth 158 (4 : Fin ((158 + 15) / 16))),
    firstClassCheck (indexFromSlice (4 : Fin ((158 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart5 : ∀ i : Fin (indexSliceWidth 158 (5 : Fin ((158 + 15) / 16))),
    firstClassCheck (indexFromSlice (5 : Fin ((158 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart6 : ∀ i : Fin (indexSliceWidth 158 (6 : Fin ((158 + 15) / 16))),
    firstClassCheck (indexFromSlice (6 : Fin ((158 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart7 : ∀ i : Fin (indexSliceWidth 158 (7 : Fin ((158 + 15) / 16))),
    firstClassCheck (indexFromSlice (7 : Fin ((158 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart8 : ∀ i : Fin (indexSliceWidth 158 (8 : Fin ((158 + 15) / 16))),
    firstClassCheck (indexFromSlice (8 : Fin ((158 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart9 : ∀ i : Fin (indexSliceWidth 158 (9 : Fin ((158 + 15) / 16))),
    firstClassCheck (indexFromSlice (9 : Fin ((158 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel

theorem firstClassAll : ∀ i : Fin 158, firstClassCheck i := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact firstClassPart0
  · exact firstClassPart1
  · exact firstClassPart2
  · exact firstClassPart3
  · exact firstClassPart4
  · exact firstClassPart5
  · exact firstClassPart6
  · exact firstClassPart7
  · exact firstClassPart8
  · exact firstClassPart9

/-- The cell routes for the selected base flag positions. -/
def routeRows (i : Fin 42) : Array (Route 2) :=
  (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1
    then RouteRow000 else RouteRow003) else (if i.val < 3 then RouteRow006 else (if i.val < 4
    then RouteRow007 else RouteRow012))) else (if i.val < 7 then (if i.val < 6 then RouteRow013
    else RouteRow014) else (if i.val < 8 then RouteRow019 else (if i.val < 9 then RouteRow020
    else RouteRow021)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then
    RouteRow022 else RouteRow025) else (if i.val < 13 then RouteRow026 else (if i.val < 14 then
    RouteRow029 else RouteRow030))) else (if i.val < 18 then (if i.val < 16 then RouteRow031
    else (if i.val < 17 then RouteRow032 else RouteRow033)) else (if i.val < 19 then RouteRow035
    else (if i.val < 20 then RouteRow036 else RouteRow038))))) else (if i.val < 31 then (if
    i.val < 26 then (if i.val < 23 then (if i.val < 22 then RouteRow039 else RouteRow061) else
    (if i.val < 24 then RouteRow063 else (if i.val < 25 then RouteRow064 else RouteRow065)))
    else (if i.val < 28 then (if i.val < 27 then RouteRow066 else RouteRow069) else (if i.val <
    29 then RouteRow071 else (if i.val < 30 then RouteRow072 else RouteRow073)))) else (if i.val
    < 36 then (if i.val < 33 then (if i.val < 32 then RouteRow074 else RouteRow075) else (if
    i.val < 34 then RouteRow133 else (if i.val < 35 then RouteRow136 else RouteRow138))) else
    (if i.val < 39 then (if i.val < 37 then RouteRow142 else (if i.val < 38 then RouteRow145
    else RouteRow146)) else (if i.val < 40 then RouteRow148 else (if i.val < 41 then RouteRow152
    else RouteRow155))))))

/-- Read the route to a representative from a base row and column. -/
def rowRoute (a : Fin 42) (j : Fin 158) : Route 2 :=
  ((routeRows a)[j.val - (bases a).val]?).getD default

private theorem rowAt (a : Fin 42) (j : Fin 158)
    (index : ℕ) (row : Array (Route 2)) (h : bases a ≤ j)
    (valid : index ≤ j.val → gluingEither (present := flagsPresent) (blockIndex index, j)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (row[j.val - index]?.getD default)).keys) (bound : index < 158)
    (hb : bases a = blockIndex index) (hr : routeRows a = row) :
    gluingEither (present := flagsPresent) (bases a, j)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  have hi : index ≤ j.val := by
    rw [hb] at h
    change (blockIndex index).val ≤ j.val at h
    simpa only [blockIndex_value index bound] using h
  unfold rowRoute
  rw [hb, hr, blockIndex_value index bound]
  exact valid hi

theorem rowKeys_eq (a : Fin 42) (j : Fin 158) (h : bases a ≤ j) :
    gluingEither (present := flagsPresent) (bases a, j)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  fin_cases a
  · exact rowAt _ _ 0 _ h (RouteRow000Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 3 _ h (RouteRow003Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 6 _ h (RouteRow006Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 7 _ h (RouteRow007Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 12 _ h (RouteRow012Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 13 _ h (RouteRow013Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 14 _ h (RouteRow014Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 19 _ h (RouteRow019Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 20 _ h (RouteRow020Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 21 _ h (RouteRow021Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 22 _ h (RouteRow022Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 25 _ h (RouteRow025Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 26 _ h (RouteRow026Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 29 _ h (RouteRow029Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 30 _ h (RouteRow030Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 31 _ h (RouteRow031Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 32 _ h (RouteRow032Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 33 _ h (RouteRow033Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 35 _ h (RouteRow035Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 36 _ h (RouteRow036Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 38 _ h (RouteRow038Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 39 _ h (RouteRow039Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 61 _ h (RouteRow061Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 63 _ h (RouteRow063Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 64 _ h (RouteRow064Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 65 _ h (RouteRow065Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 66 _ h (RouteRow066Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 69 _ h (RouteRow069Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 71 _ h (RouteRow071Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 72 _ h (RouteRow072Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 73 _ h (RouteRow073Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 74 _ h (RouteRow074Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 75 _ h (RouteRow075Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 133 _ h (RouteRow133Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 136 _ h (RouteRow136Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 138 _ h (RouteRow138Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 142 _ h (RouteRow142Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 145 _ h (RouteRow145Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 146 _ h (RouteRow146Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 148 _ h (RouteRow148Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 152 _ h (RouteRow152Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 155 _ h (RouteRow155Valid j) (by decide) (by checked_rfl) (by checked_rfl)

/-- Apply the first row route's actions to the specified column position. -/
def firstColumn (i j : Fin 158) : Fin 158 := (run actions (firstRoute i).2 (j, j)).2


/-- Evaluate the same action on a column using its already verified packed images. -/
def fastColumn (i j : Fin 158) : Fin 158 :=
  ⟨(runPacked 158 8 packedImages (firstRoute i).2 (j.val, j.val)).2 % 158,
    Nat.mod_lt _ (by decide)⟩

theorem fastColumn_eq (i j : Fin 158) : fastColumn i j = firstColumn i j := by
  have h := (runPacked_eq packedImages imageTable packedImages_eq (firstRoute i).2 j j).trans
    (runNat_eq actions imageTable imageTable_eq (firstRoute i).2 (j, j))
  apply Fin.ext
  change (runPacked 158 8 packedImages (firstRoute i).2 (j.val, j.val)).2 % 158 = _
  rw [h]
  exact Nat.mod_eq_of_lt (firstColumn i j).isLt

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 158) : Route 2 :=
  if firstBase i ≤ firstBase j then rowRoute (firstRoute i).1 (fastColumn i j)
  else rowRoute (firstRoute j).1 (fastColumn j i)

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 158) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)).keys

theorem firstCell_keys (i j : Fin 158) (h : firstBase i ≤ firstBase j) :
    gluingEither (present := flagsPresent) (i, j)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (rowRoute (firstRoute i).1 (firstColumn i j))).keys := by
  have hs := run_preserves_class actions firstBase (fun g i => (firstClassAll i).2.2 g)
    (firstRoute i).2 j
  have hleader : firstBase i ≤ firstBase (firstColumn i j) := hs ▸ h
  have heligible := hleader.trans (firstClassAll (firstColumn i j)).2.1
  exact gluingEither_of_cell actions (firstRoute i).2 i j _ (Fin.ext (firstClassAll i).1) _
    (rowKeys_eq _ _ heligible)

theorem keys_eq (i j : Fin 158) (_h : i ≤ j) :
    gluingEither (present := flagsPresent) (i, j) (keys i j) := by
  by_cases h : firstBase i ≤ firstBase j
  · simpa only [keys, routeAt, fastColumn_eq, ite_eq_left h] using firstCell_keys i j h
  · have hs := firstCell_keys j i (le_of_not_ge h)
    simpa only [keys, routeAt, fastColumn_eq, ite_eq_right h] using (gluingEither_swap _ _ _).mpr hs

end EN.Certificate.ReplayFlagActions.Block340
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block340 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block340



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block340.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block340.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block340.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block340.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block340.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block340.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_either H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block340.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block340.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block340.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block340
end
end
end
