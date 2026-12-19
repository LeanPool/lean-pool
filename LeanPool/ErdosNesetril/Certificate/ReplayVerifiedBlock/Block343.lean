/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock343.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock343.B0009
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block343.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericPackedRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan338345
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherGluing
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block343Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions

/-! Check gluing witnesses and assemble the verified table for block 343. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block343.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block343.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block343



open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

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
    Representatives2304.representativesPart, Representatives2336.representativesPart,
    Representatives2368.representativesPart, Representatives2400.representativesPart,
    Representatives2432.representativesPart, Representatives2464.representativesPart,
    Representatives2496.representativesPart, Representatives2528.representativesPart,
    Representatives2560.representativesPart, Representatives2592.representativesPart,
    Representatives2624.representativesPart, Representatives2656.representativesPart,
    Representatives2688.representativesPart, Representatives2720.representativesPart,
    Representatives2752.representativesPart, Representatives2784.representativesPart,
    Representatives2816.representativesPart, Representatives2848.representativesPart,
    Representatives2880.representativesPart, Representatives2912.representativesPart,
    Representatives2944.representativesPart, Representatives2976.representativesPart,
    Representatives3008.representativesPart, Representatives3040.representativesPart,
    Representatives3072.representativesPart, Representatives3104.representativesPart,
    Representatives3136.representativesPart, Representatives3168.representativesPart,
    Representatives3200.representativesPart, Representatives3232.representativesPart,
    Representatives3264.representativesPart, Representatives3296.representativesPart,
    Representatives3328.representativesPart, Representatives3360.representativesPart,
    Representatives3392.representativesPart, Representatives3424.representativesPart,
    Representatives3456.representativesPart, Representatives3488.representativesPart,
    Representatives3520.representativesPart, Representatives3552.representativesPart,
    Representatives3584.representativesPart, Representatives3616.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block343
end
end

/- EN.Certificate.ReplayFlagActions.Block343.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block343



open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction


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
/-- The data at page 2368 of the chunked certificate array. -/
def page2368 : RepresentativePage block root flagsPresent where
  representatives := Representatives2368.representativesPart
  coordinates := points2368
  checked := coordinatesOfList Representatives2368.representativesPart points2368 (by checked_rfl)
/-- The data at page 2400 of the chunked certificate array. -/
def page2400 : RepresentativePage block root flagsPresent where
  representatives := Representatives2400.representativesPart
  coordinates := points2400
  checked := coordinatesOfList Representatives2400.representativesPart points2400 (by checked_rfl)
/-- The data at page 2432 of the chunked certificate array. -/
def page2432 : RepresentativePage block root flagsPresent where
  representatives := Representatives2432.representativesPart
  coordinates := points2432
  checked := coordinatesOfList Representatives2432.representativesPart points2432 (by checked_rfl)
/-- The data at page 2464 of the chunked certificate array. -/
def page2464 : RepresentativePage block root flagsPresent where
  representatives := Representatives2464.representativesPart
  coordinates := points2464
  checked := coordinatesOfList Representatives2464.representativesPart points2464 (by checked_rfl)
/-- The data at page 2496 of the chunked certificate array. -/
def page2496 : RepresentativePage block root flagsPresent where
  representatives := Representatives2496.representativesPart
  coordinates := points2496
  checked := coordinatesOfList Representatives2496.representativesPart points2496 (by checked_rfl)
/-- The data at page 2528 of the chunked certificate array. -/
def page2528 : RepresentativePage block root flagsPresent where
  representatives := Representatives2528.representativesPart
  coordinates := points2528
  checked := coordinatesOfList Representatives2528.representativesPart points2528 (by checked_rfl)
/-- The data at page 2560 of the chunked certificate array. -/
def page2560 : RepresentativePage block root flagsPresent where
  representatives := Representatives2560.representativesPart
  coordinates := points2560
  checked := coordinatesOfList Representatives2560.representativesPart points2560 (by checked_rfl)
/-- The data at page 2592 of the chunked certificate array. -/
def page2592 : RepresentativePage block root flagsPresent where
  representatives := Representatives2592.representativesPart
  coordinates := points2592
  checked := coordinatesOfList Representatives2592.representativesPart points2592 (by checked_rfl)
/-- The data at page 2624 of the chunked certificate array. -/
def page2624 : RepresentativePage block root flagsPresent where
  representatives := Representatives2624.representativesPart
  coordinates := points2624
  checked := coordinatesOfList Representatives2624.representativesPart points2624 (by checked_rfl)
/-- The data at page 2656 of the chunked certificate array. -/
def page2656 : RepresentativePage block root flagsPresent where
  representatives := Representatives2656.representativesPart
  coordinates := points2656
  checked := coordinatesOfList Representatives2656.representativesPart points2656 (by checked_rfl)
/-- The data at page 2688 of the chunked certificate array. -/
def page2688 : RepresentativePage block root flagsPresent where
  representatives := Representatives2688.representativesPart
  coordinates := points2688
  checked := coordinatesOfList Representatives2688.representativesPart points2688 (by checked_rfl)
/-- The data at page 2720 of the chunked certificate array. -/
def page2720 : RepresentativePage block root flagsPresent where
  representatives := Representatives2720.representativesPart
  coordinates := points2720
  checked := coordinatesOfList Representatives2720.representativesPart points2720 (by checked_rfl)
/-- The data at page 2752 of the chunked certificate array. -/
def page2752 : RepresentativePage block root flagsPresent where
  representatives := Representatives2752.representativesPart
  coordinates := points2752
  checked := coordinatesOfList Representatives2752.representativesPart points2752 (by checked_rfl)
/-- The data at page 2784 of the chunked certificate array. -/
def page2784 : RepresentativePage block root flagsPresent where
  representatives := Representatives2784.representativesPart
  coordinates := points2784
  checked := coordinatesOfList Representatives2784.representativesPart points2784 (by checked_rfl)
/-- The data at page 2816 of the chunked certificate array. -/
def page2816 : RepresentativePage block root flagsPresent where
  representatives := Representatives2816.representativesPart
  coordinates := points2816
  checked := coordinatesOfList Representatives2816.representativesPart points2816 (by checked_rfl)
/-- The data at page 2848 of the chunked certificate array. -/
def page2848 : RepresentativePage block root flagsPresent where
  representatives := Representatives2848.representativesPart
  coordinates := points2848
  checked := coordinatesOfList Representatives2848.representativesPart points2848 (by checked_rfl)
/-- The data at page 2880 of the chunked certificate array. -/
def page2880 : RepresentativePage block root flagsPresent where
  representatives := Representatives2880.representativesPart
  coordinates := points2880
  checked := coordinatesOfList Representatives2880.representativesPart points2880 (by checked_rfl)
/-- The data at page 2912 of the chunked certificate array. -/
def page2912 : RepresentativePage block root flagsPresent where
  representatives := Representatives2912.representativesPart
  coordinates := points2912
  checked := coordinatesOfList Representatives2912.representativesPart points2912 (by checked_rfl)
/-- The data at page 2944 of the chunked certificate array. -/
def page2944 : RepresentativePage block root flagsPresent where
  representatives := Representatives2944.representativesPart
  coordinates := points2944
  checked := coordinatesOfList Representatives2944.representativesPart points2944 (by checked_rfl)
/-- The data at page 2976 of the chunked certificate array. -/
def page2976 : RepresentativePage block root flagsPresent where
  representatives := Representatives2976.representativesPart
  coordinates := points2976
  checked := coordinatesOfList Representatives2976.representativesPart points2976 (by checked_rfl)
/-- The data at page 3008 of the chunked certificate array. -/
def page3008 : RepresentativePage block root flagsPresent where
  representatives := Representatives3008.representativesPart
  coordinates := points3008
  checked := coordinatesOfList Representatives3008.representativesPart points3008 (by checked_rfl)
/-- The data at page 3040 of the chunked certificate array. -/
def page3040 : RepresentativePage block root flagsPresent where
  representatives := Representatives3040.representativesPart
  coordinates := points3040
  checked := coordinatesOfList Representatives3040.representativesPart points3040 (by checked_rfl)
/-- The data at page 3072 of the chunked certificate array. -/
def page3072 : RepresentativePage block root flagsPresent where
  representatives := Representatives3072.representativesPart
  coordinates := points3072
  checked := coordinatesOfList Representatives3072.representativesPart points3072 (by checked_rfl)
/-- The data at page 3104 of the chunked certificate array. -/
def page3104 : RepresentativePage block root flagsPresent where
  representatives := Representatives3104.representativesPart
  coordinates := points3104
  checked := coordinatesOfList Representatives3104.representativesPart points3104 (by checked_rfl)
/-- The data at page 3136 of the chunked certificate array. -/
def page3136 : RepresentativePage block root flagsPresent where
  representatives := Representatives3136.representativesPart
  coordinates := points3136
  checked := coordinatesOfList Representatives3136.representativesPart points3136 (by checked_rfl)
/-- The data at page 3168 of the chunked certificate array. -/
def page3168 : RepresentativePage block root flagsPresent where
  representatives := Representatives3168.representativesPart
  coordinates := points3168
  checked := coordinatesOfList Representatives3168.representativesPart points3168 (by checked_rfl)
/-- The data at page 3200 of the chunked certificate array. -/
def page3200 : RepresentativePage block root flagsPresent where
  representatives := Representatives3200.representativesPart
  coordinates := points3200
  checked := coordinatesOfList Representatives3200.representativesPart points3200 (by checked_rfl)
/-- The data at page 3232 of the chunked certificate array. -/
def page3232 : RepresentativePage block root flagsPresent where
  representatives := Representatives3232.representativesPart
  coordinates := points3232
  checked := coordinatesOfList Representatives3232.representativesPart points3232 (by checked_rfl)
/-- The data at page 3264 of the chunked certificate array. -/
def page3264 : RepresentativePage block root flagsPresent where
  representatives := Representatives3264.representativesPart
  coordinates := points3264
  checked := coordinatesOfList Representatives3264.representativesPart points3264 (by checked_rfl)
/-- The data at page 3296 of the chunked certificate array. -/
def page3296 : RepresentativePage block root flagsPresent where
  representatives := Representatives3296.representativesPart
  coordinates := points3296
  checked := coordinatesOfList Representatives3296.representativesPart points3296 (by checked_rfl)
/-- The data at page 3328 of the chunked certificate array. -/
def page3328 : RepresentativePage block root flagsPresent where
  representatives := Representatives3328.representativesPart
  coordinates := points3328
  checked := coordinatesOfList Representatives3328.representativesPart points3328 (by checked_rfl)
/-- The data at page 3360 of the chunked certificate array. -/
def page3360 : RepresentativePage block root flagsPresent where
  representatives := Representatives3360.representativesPart
  coordinates := points3360
  checked := coordinatesOfList Representatives3360.representativesPart points3360 (by checked_rfl)
/-- The data at page 3392 of the chunked certificate array. -/
def page3392 : RepresentativePage block root flagsPresent where
  representatives := Representatives3392.representativesPart
  coordinates := points3392
  checked := coordinatesOfList Representatives3392.representativesPart points3392 (by checked_rfl)
/-- The data at page 3424 of the chunked certificate array. -/
def page3424 : RepresentativePage block root flagsPresent where
  representatives := Representatives3424.representativesPart
  coordinates := points3424
  checked := coordinatesOfList Representatives3424.representativesPart points3424 (by checked_rfl)
/-- The data at page 3456 of the chunked certificate array. -/
def page3456 : RepresentativePage block root flagsPresent where
  representatives := Representatives3456.representativesPart
  coordinates := points3456
  checked := coordinatesOfList Representatives3456.representativesPart points3456 (by checked_rfl)
/-- The data at page 3488 of the chunked certificate array. -/
def page3488 : RepresentativePage block root flagsPresent where
  representatives := Representatives3488.representativesPart
  coordinates := points3488
  checked := coordinatesOfList Representatives3488.representativesPart points3488 (by checked_rfl)
/-- The data at page 3520 of the chunked certificate array. -/
def page3520 : RepresentativePage block root flagsPresent where
  representatives := Representatives3520.representativesPart
  coordinates := points3520
  checked := coordinatesOfList Representatives3520.representativesPart points3520 (by checked_rfl)
/-- The data at page 3552 of the chunked certificate array. -/
def page3552 : RepresentativePage block root flagsPresent where
  representatives := Representatives3552.representativesPart
  coordinates := points3552
  checked := coordinatesOfList Representatives3552.representativesPart points3552 (by checked_rfl)
/-- The data at page 3584 of the chunked certificate array. -/
def page3584 : RepresentativePage block root flagsPresent where
  representatives := Representatives3584.representativesPart
  coordinates := points3584
  checked := coordinatesOfList Representatives3584.representativesPart points3584 (by checked_rfl)
/-- The data at page 3616 of the chunked certificate array. -/
def page3616 : RepresentativePage block root flagsPresent where
  representatives := Representatives3616.representativesPart
  coordinates := points3616
  checked := coordinatesOfList Representatives3616.representativesPart points3616 (by checked_rfl)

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
    page2304, page2336, page2368, page2400, page2432, page2464, page2496, page2528, page2560,
    page2592, page2624, page2656, page2688, page2720, page2752, page2784, page2816, page2848,
    page2880, page2912, page2944, page2976, page3008, page3040, page3072, page3104, page3136,
    page3168, page3200, page3232, page3264, page3296, page3328, page3360, page3392, page3424,
    page3456, page3488, page3520, page3552, page3584, page3616]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := by
  checked_rfl


theorem numericPages_eq : numericPages = representativePages.map (fun page => page.coordinates)
    := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block343
end
end
end

/- EN.Certificate.ReplayFlagActions.Block343.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block343.PackedCoordinates -/
section
namespace EN.Certificate.ReplayFlagActions.Block343



open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "463902251692872762066316609267782207898910695770267667317101674091774\
    2249924009044680855912025942240315892887244273377072021659674083715583097579172548278998\
    9729595016781673038390257470843218893805548417640687779871052931076331483100674878232173\
    8166423254059935279414643924350945844737595742536891320887478592304330624582727546551739\
    2595541249606330421496997085554889934016881764263192198652999460653773797814122515379927\
    1574908876929833275066198955722440008272578046893377160659842886113536906202058442629221\
    3522261950430818985557102049103337093974523124880605332976186098909009422881950003283419\
    2611960405195232619979001743689474937435806178104884205633658818708186840036977065298493\
    897355958314393958339482845447171")
    ,
    (certificateNumeral% "465669406829406602818352690932972438220020754426067872824837244358986\
    0303617598135262938358371835959161043735627341066048791982472193760772553175871874707218\
    9874880634796011864700879130706487077145233905303132674465516866759210799210683808063533\
    9145190839912319677415516726705953478865928037409786220003505153943989565849591841195729\
    3359307528900588396725700329757278190802622857528693938129312001708624668434537051250419\
    2923421267197719462986867943279492617140380154855104011338359984060861602799108991141131\
    3698528863388743325962002782079119242060130368418797077172300411856608541240002203883318\
    6261140592231537310401586822000153027272253360027731502425890406546496879515443515106740\
    947104498617650780772618675421185")]

theorem packedPart0 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (0 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (0 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (0 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart1 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (1 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (1 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (1 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart2 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (2 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (2 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (2 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart3 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (3 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (3 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (3 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart4 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (4 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (4 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (4 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart5 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (5 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (5 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (5 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart6 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (6 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (6 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (6 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart7 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (7 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (7 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (7 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart8 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (8 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (8 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (8 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart9 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (9 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (9 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (9 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart10 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (10 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (10 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (10 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart11 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (11 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (11 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (11 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart12 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (12 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (12 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (12 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart13 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (13 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (13 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (13 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart14 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (14 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (14 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (14 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart15 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (15 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (15 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (15 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart16 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 265 (16 : Fin ((265 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (16 : Fin ((265 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (16 : Fin ((265 + 15) / 16)) i).val]! := by decide +kernel

theorem packedImages_eq (g : Fin 2) : ∀ i : Fin 265,
    packedImage 9 (packedImages g) i.val = (imageTable g)[i.val]! := by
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
  · exact packedPart10 g
  · exact packedPart11 g
  · exact packedPart12 g
  · exact packedPart13 g
  · exact packedPart14 g
  · exact packedPart15 g
  · exact packedPart16 g

end EN.Certificate.ReplayFlagActions.Block343
end

/- EN.Certificate.ReplayFlagActions.Block343.Routes000 -/
section
namespace EN.Certificate.ReplayFlagActions.Block343


/-- Decode a coordinate page without stepping over each earlier page. -/
def coordinatePage (q : ℕ) : Array (ℕ × ℕ) :=
  (if q < 57 then (if q < 28 then (if q < 14 then (if q < 7 then (if q < 3 then (if q < 1 then
    points0000 else (if q < 2 then points0032 else points0064)) else (if q < 5 then (if q < 4
    then points0096 else points0128) else (if q < 6 then points0160 else points0192))) else (if
    q < 10 then (if q < 8 then points0224 else (if q < 9 then points0256 else points0288)) else
    (if q < 12 then (if q < 11 then points0320 else points0352) else (if q < 13 then points0384
    else points0416)))) else (if q < 21 then (if q < 17 then (if q < 15 then points0448 else (if
    q < 16 then points0480 else points0512)) else (if q < 19 then (if q < 18 then points0544
    else points0576) else (if q < 20 then points0608 else points0640))) else (if q < 24 then (if
    q < 22 then points0672 else (if q < 23 then points0704 else points0736)) else (if q < 26
    then (if q < 25 then points0768 else points0800) else (if q < 27 then points0832 else
    points0864))))) else (if q < 42 then (if q < 35 then (if q < 31 then (if q < 29 then
    points0896 else (if q < 30 then points0928 else points0960)) else (if q < 33 then (if q < 32
    then points0992 else points1024) else (if q < 34 then points1056 else points1088))) else (if
    q < 38 then (if q < 36 then points1120 else (if q < 37 then points1152 else points1184))
    else (if q < 40 then (if q < 39 then points1216 else points1248) else (if q < 41 then
    points1280 else points1312)))) else (if q < 49 then (if q < 45 then (if q < 43 then
    points1344 else (if q < 44 then points1376 else points1408)) else (if q < 47 then (if q < 46
    then points1440 else points1472) else (if q < 48 then points1504 else points1536))) else (if
    q < 53 then (if q < 51 then (if q < 50 then points1568 else points1600) else (if q < 52 then
    points1632 else points1664)) else (if q < 55 then (if q < 54 then points1696 else
    points1728) else (if q < 56 then points1760 else points1792)))))) else (if q < 85 then (if q
    < 71 then (if q < 64 then (if q < 60 then (if q < 58 then points1824 else (if q < 59 then
    points1856 else points1888)) else (if q < 62 then (if q < 61 then points1920 else
    points1952) else (if q < 63 then points1984 else points2016))) else (if q < 67 then (if q <
    65 then points2048 else (if q < 66 then points2080 else points2112)) else (if q < 69 then
    (if q < 68 then points2144 else points2176) else (if q < 70 then points2208 else
    points2240)))) else (if q < 78 then (if q < 74 then (if q < 72 then points2272 else (if q <
    73 then points2304 else points2336)) else (if q < 76 then (if q < 75 then points2368 else
    points2400) else (if q < 77 then points2432 else points2464))) else (if q < 81 then (if q <
    79 then points2496 else (if q < 80 then points2528 else points2560)) else (if q < 83 then
    (if q < 82 then points2592 else points2624) else (if q < 84 then points2656 else
    points2688))))) else (if q < 99 then (if q < 92 then (if q < 88 then (if q < 86 then
    points2720 else (if q < 87 then points2752 else points2784)) else (if q < 90 then (if q < 89
    then points2816 else points2848) else (if q < 91 then points2880 else points2912))) else (if
    q < 95 then (if q < 93 then points2944 else (if q < 94 then points2976 else points3008))
    else (if q < 97 then (if q < 96 then points3040 else points3072) else (if q < 98 then
    points3104 else points3136)))) else (if q < 106 then (if q < 102 then (if q < 100 then
    points3168 else (if q < 101 then points3200 else points3232)) else (if q < 104 then (if q <
    103 then points3264 else points3296) else (if q < 105 then points3328 else points3360)))
    else (if q < 110 then (if q < 108 then (if q < 107 then points3392 else points3424) else (if
    q < 109 then points3456 else points3488)) else (if q < 112 then (if q < 111 then points3520
    else points3552) else (if q < 113 then points3584 else points3616)))))))

theorem coordinatePage_table : (List.range 114).map coordinatePage = numericPages.toList := by
  checked_rfl

/-- Look up the array of representative coordinates for a given page. -/
def coordinateLookup (q : ℕ) : Option (Array (ℕ × ℕ)) :=
  if q < 114 then some (coordinatePage q) else none

theorem coordinateLookup_eq (q : ℕ) : numericPages[q]? = coordinateLookup q := by
  have h := congrArg (fun xs => xs[q]?) coordinatePage_table
  simp only [List.getElem?_map, Array.getElem?_toList] at h
  unfold coordinateLookup
  by_cases hi : q < 114
  · rw [List.getElem?_range hi] at h
    exact h.symm.trans (by rw [ite_eq_left hi]; rfl)
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)] at h
    exact h.symm.trans (by rw [ite_eq_right hi]; rfl)

end EN.Certificate.ReplayFlagActions.Block343

section
section
namespace EN.Certificate.ReplayFlagActions.Block343


open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;2:;2:100;1:000;3:;4:;5:;6:;7:;8:;9:;\
    10:;11:;12:;13:;14:;15:;16:;17:;18:;19:;18:100;19:100;20:;16:100;17:100;21:;22:;23:;24:;25\
    :;26:;27:;28:;29:;30:;31:;32:;33:;34:;35:;36:;37:;38:;39:;40:;41:;42:;43:;44:;45:;46:;47:;\
    48:;49:;50:;51:;52:;53:;54:;55:;56:;57:;58:;59:;60:;3:100;4:100;12:100;13:100;10:100;11:10\
    0;8:100;9:100;5:100;6:100;7:100;61:;62:;63:;64:;64:100;62:100;63:100;21:100;27:100;25:100;\
    24:100;26:100;22:100;23:100;65:;66:;67:;68:;68:100;69:;66:100;67:100;70:;71:;72:;73:;74:;7\
    5:;76:;77:;78:;79:;80:;81:;82:;83:;84:;85:;86:;87:;88:;89:;90:;91:;92:;93:;94:;95:;96:;97:\
    \x3b98:;99:;100:;101:;28:100;29:100;36:100;37:100;34:100;35:100;32:100;33:100;30:100;31:10\
    0;38:100;70:100;74:100;76:100;73:100;72:100;71:100;75:100;46:100;51:100;49:100;48:100;50:1\
    00;47:100;52:100;85:100;90:100;92:100;88:100;87:100;89:100;86:100;91:100;102:;103:;104:;10\
    4:100;103:100;105:;105:100;106:;107:;108:;109:;110:;111:;112:;113:;114:;115:;116:;116:100;\
    117:;115:100;118:;118:100;119:;120:;121:;122:;123:;124:;125:;126:;127:;39:100;44:100;43:10\
    0;42:100;40:100;41:100;45:100;77:100;82:100;84:100;81:100;80:100;78:100;79:100;83:100;53:1\
    00;59:100;57:100;56:100;58:100;54:100;55:100;60:100;93:100;99:100;101:100;97:100;96:100;98\
    :100;94:100;95:100;100:100;106:100;111:100;110:100;109:100;107:100;113:100;108:100;112:100\
    \x3b128:;129:;130:;131:;131:100;129:100;132:;130:100;132:100;119:100;125:100;123:100;122:1\
    00;124:100;120:100;127:100;121:100;126:100;133:;134:;135:;136:;136:100;137:;134:100;138:;1\
    35:100;138:100"
/-- The recorded number of reversed routes for row 000. -/
def RouteRow000Reversals : ℕ := 16

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 265) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow000Reversals j.val == 1)
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 265, RouteRow000Check j :=
  Scan338345.checkRow (w := 265) RouteRow000 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow000Reversals j == 1)
    (0, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 005. -/
def RouteRow005 : Array (Route 2) := doubleRoutes% "3:;5:1;18:10;32:101;36:01;139:;140:;141:;1\
    42:;143:;144:;145:;146:;147:;148:;149:;150:;151:;152:;153:;154:;155:;156:;157:;158:;159:;1\
    60:;161:;162:;163:;164:;165:;166:;167:;168:;169:;170:;171:;156:0;172:;173:;174:;175:;176:;\
    177:;178:;179:;180:;181:;182:;183:;184:;185:;186:;187:;188:;189:;190:;191:;192:;193:;194:;\
    195:;196:;197:;198:;199:;200:;201:;202:;203:;204:;205:;206:;207:;208:;209:;210:;211:;212:;\
    213:;214:;215:;216:;217:;218:;219:;220:;221:;222:;223:;224:;225:;226:;227:;228:;229:;230:;\
    231:;232:;233:;234:;235:;236:;237:;238:;239:;240:;241:;242:;243:;244:;245:;246:;247:;248:;\
    249:;250:;251:;252:;253:;254:;255:;256:;257:;258:;259:;260:;261:;262:;263:;264:;265:;266:;\
    208:00;267:;268:;269:;270:;271:;272:;273:;274:;275:;276:;277:;278:;279:;280:;281:;282:;283\
    :;284:;285:;286:;287:;288:;289:;290:;291:;292:;293:;294:;295:;296:;297:;298:;299:;300:;301\
    :;302:;303:;304:;305:;306:;307:;308:;309:;310:;311:;312:;313:;314:;315:;316:;317:;318:;319\
    :;320:;321:;322:;323:;324:;325:;326:;327:;328:;329:;330:;331:;332:;333:;334:;335:;336:;337\
    :;338:;339:;340:;341:;342:;343:;344:;345:;346:;347:;348:;349:;350:;351:;352:;353:;354:;355\
    :;356:;357:;358:;359:;360:;361:;362:;363:;364:;365:;366:;367:;368:;369:;370:;371:;372:;373\
    :;374:;375:;376:;377:;378:;379:;380:;381:;382:;383:;384:;385:;386:;387:;388:;389:;390:;391\
    :;392:;393:;394:;395:;396:"
/-- The recorded number of reversed routes for row 005. -/
def RouteRow005Reversals : ℕ := 21778071482940061661655974875908043440159

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 265) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow005Reversals j.val == 1)
    (5, 0 + j.val) = true

theorem RouteRow005OK : ∀ j : Fin 265, RouteRow005Check j :=
  Scan338345.checkRow (w := 265) RouteRow005 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow005Reversals j == 1)
    (5, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "4:;6:1;19:10;33:101;37:01;140:;397:;142:1;\
    398:;399:;400:;401:;402:;403:;404:;405:;406:;407:;408:;409:;155:10;410:;172:101;411:;412:;\
    413:;414:;415:;416:;417:;418:;419:;420:;421:;422:;423:;424:;425:;157:0;411:0;426:;427:;176\
    :01;428:;429:;430:;431:;432:;433:;434:;435:;436:;437:;438:;439:;440:;441:;442:;443:;444:;4\
    45:;446:;447:;448:;449:;450:;451:;201:100;452:;453:;454:;455:;456:;457:;458:;267:000;459:;\
    460:;461:;462:;463:;464:;465:;466:;467:;468:;469:;470:;471:;472:;473:;474:;475:;476:;477:;\
    478:;479:;480:;481:;482:;483:;484:;485:;486:;487:;488:;489:;490:;491:;492:;493:;494:;495:;\
    496:;497:;498:;499:;500:;501:;502:;503:;504:;505:;506:;507:;508:;509:;510:;511:;512:;513:;\
    514:;515:;516:;209:00;459:00;517:;518:;271:001;519:;520:;521:;522:;523:;524:;525:;526:;527\
    :;528:;529:;530:;531:;532:;533:;534:;535:;536:;537:;538:;539:;540:;541:;542:;543:;544:;545\
    :;546:;547:;548:;549:;550:;551:;552:;553:;554:;555:;556:;557:;558:;559:;560:;561:;562:;563\
    :;564:;565:;566:;567:;568:;569:;570:;571:;572:;573:;574:;575:;576:;577:;578:;579:;580:;581\
    :;582:;583:;584:;585:;586:;587:;588:;589:;590:;591:;592:;593:;594:;595:;596:;597:;598:;599\
    :;600:;601:;602:;603:;604:;605:;606:;607:;608:;609:;610:;611:;612:;613:;614:;615:;616:;617\
    :;618:;619:;620:;621:;622:;623:;624:;625:;626:;627:;628:;629:;630:;631:;632:;633:;634:;635\
    :;636:;637:;638:;639:;640:;641:;642:;643:;644:"
/-- The recorded number of reversed routes for row 006. -/
def RouteRow006Reversals : ℕ := 413783358175861171609390028457799668727999

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 265) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow006Reversals j.val == 1)
    (6, 0 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 265, RouteRow006Check j :=
  Scan338345.checkRow (w := 265) RouteRow006 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow006Reversals j == 1)
    (6, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 009. -/
def RouteRow009 : Array (Route 2) := doubleRoutes% "7:;7:1;20:0;38:101;38:01;143:;399:;143:1;3\
    99:1;645:;646:;647:;648:;649:;648:1;649:1;650:;651:;652:;653:;158:10;412:10;177:101;429:10\
    1;654:;655:;656:;657:;658:;659:;660:;661:;662:;663:;652:1;653:1;650:1;651:1;158:0;412:0;65\
    5:1;656:1;177:01;429:01;654:0;658:1;657:1;659:1;660:1;663:1;661:1;662:1;664:;664:1;665:;66\
    6:;667:;666:1;667:1;668:;668:1;669:;670:;671:;672:;671:1;672:1;210:100;460:100;673:;674:;6\
    75:;676:;677:;678:;274:000;522:000;679:;680:;681:;682:;683:;684:;685:;686:;687:;688:;689:;\
    690:;691:;692:;693:;694:;695:;696:;697:;698:;699:;700:;701:;702:;703:;704:;705:;706:;707:;\
    708:;709:;710:;711:;712:;713:;714:;715:;716:;717:;718:;719:;720:;721:;722:;723:;724:;725:;\
    726:;727:;728:;729:;730:;731:;732:;733:;673:1;674:1;210:00;460:00;675:1;676:1;274:001;522:\
    001;677:1;678:1;679:1;681:1;680:1;682:1;683:1;685:1;684:1;686:1;703:1;702:1;704:1;706:1;70\
    7:1;705:1;708:1;710:1;709:1;711:1;712:1;714:1;715:1;713:1;716:1;688:1;687:1;689:1;692:1;69\
    0:1;691:1;693:1;695:1;694:1;696:1;697:1;700:1;698:1;699:1;701:1;718:1;717:1;719:1;722:1;72\
    3:1;720:1;721:1;724:1;726:1;725:1;727:1;728:1;731:1;732:1;729:1;730:1;733:1;734:;734:1;735\
    :;736:;736:1;737:;737:1;738:;738:1;739:;740:;741:;741:1;742:;742:1;743:;744:;745:;746:;747\
    :;748:;749:;750:;751:;752:;753:;754:;755:;756:;757:;758:;759:;744:1;743:1;745:1;748:1;746:\
    1;747:1;750:1;749:1;752:1;751:1;753:1;754:1;757:1;755:1;756:1;759:1;758:1;760:;760:1;761:;\
    762:;763:;762:1;763:1;764:;764:1;765:;765:1;766:;767:;768:;769:;768:1;769:1;770:;770:1"
/-- The recorded number of reversed routes for row 009. -/
def RouteRow009Reversals : ℕ := 1110681645629943144858234236135542931587583

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 265) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow009Reversals j.val == 1)
    (9, 0 + j.val) = true

theorem RouteRow009OK : ∀ j : Fin 265, RouteRow009Check j :=
  Scan338345.checkRow (w := 265) RouteRow009 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow009Reversals j == 1)
    (9, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block343
end

section
namespace EN.Certificate.ReplayFlagActions.Block343


open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

/-- The flag-action routes for row index 010. -/
def RouteRow010 : Array (Route 2) := doubleRoutes% "8:;8:1;14:0;30:101;30:01;144:;400:;144:1;4\
    00:1;646:;771:;772:;773:;774:;773:1;774:1;775:;776:;777:;778:;150:10;406:10;170:101;424:10\
    1;650:10;779:;780:;781:;782:;783:;784:;785:;786:;787:;777:1;778:1;775:0;776:1;150:0;406:0;\
    779:1;780:1;170:01;424:01;650:0;782:1;781:1;783:1;784:1;787:1;785:1;786:1;788:;788:1;789:;\
    790:;791:;790:1;791:1;792:;792:1;793:;794:;795:;796:;795:1;796:1;206:100;457:100;797:;798:\
    \x3b799:;800:;801:;802:;272:000;520:000;677:100;803:;804:;805:;806:;807:;808:;809:;810:;81\
    1:;812:;813:;814:;815:;816:;817:;818:;819:;820:;821:;822:;823:;824:;825:;826:;827:;828:;82\
    9:;830:;831:;832:;833:;834:;835:;836:;837:;838:;839:;840:;841:;842:;843:;844:;845:;846:;84\
    7:;848:;849:;850:;851:;852:;853:;854:;855:;856:;797:1;798:1;206:00;457:00;799:1;800:1;272:\
    001;520:001;801:1;802:1;677:00;804:1;803:1;805:1;806:1;808:1;807:1;809:1;826:1;825:1;827:1\
    \x3b829:1;830:1;828:1;831:1;833:1;832:1;834:1;835:1;837:1;838:1;836:1;839:1;811:1;810:1;81\
    2:1;815:1;813:1;814:1;816:1;818:1;817:1;819:1;820:1;823:1;821:1;822:1;824:1;841:1;840:1;84\
    2:1;845:1;846:1;843:1;844:1;847:1;849:1;848:1;850:1;851:1;854:1;855:1;852:1;853:1;856:1;85\
    7:;857:1;858:;859:;859:1;860:;860:1;861:;861:1;862:;863:;864:;864:1;865:;865:1;866:;867:;8\
    68:;869:;870:;871:;872:;873:;874:;875:;876:;877:;878:;879:;880:;881:;882:;867:1;866:1;868:\
    1;871:1;869:1;870:1;873:1;872:1;875:1;874:1;876:1;877:1;880:1;878:1;879:1;882:1;881:1;883:\
    \x3b883:1;884:;885:;886:;885:1;886:1;887:;887:1;888:;888:1;889:;890:;891:;892:;891:1;892:1\
    \x3b893:;893:1"
/-- The recorded number of reversed routes for row 010. -/
def RouteRow010Reversals : ℕ := 6685867945262598930393279531749530691175423

/-- The route validity condition for a column of row 010. -/
abbrev RouteRow010Check (j : Fin 265) : Prop :=
  let route := (RouteRow010[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow010Reversals j.val == 1)
    (10, 0 + j.val) = true

theorem RouteRow010OK : ∀ j : Fin 265, RouteRow010Check j :=
  Scan338345.checkRow (w := 265) RouteRow010 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow010Reversals j == 1)
    (10, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 011. -/
def RouteRow011 : Array (Route 2) := doubleRoutes% "9:;9:1;15:0;31:101;31:01;145:;401:;145:1;4\
    01:1;647:;772:;894:;895:;896:;895:1;896:1;776:10;897:;898:;899:;151:10;407:10;171:101;425:\
    101;651:10;900:;901:;902:;903:;904:;905:;906:;907:;908:;898:1;899:1;776:0;897:0;151:0;407:\
    0;900:1;901:1;171:01;425:01;651:0;903:1;902:1;904:1;905:1;908:1;906:1;907:1;909:;909:1;910\
    :;911:;912:;911:1;912:1;913:;913:1;914:;915:;916:;917:;916:1;917:1;207:100;458:100;918:;91\
    9:;920:;921:;802:100;922:;273:000;521:000;678:100;923:;924:;925:;926:;927:;928:;929:;930:;\
    931:;932:;933:;934:;935:;936:;937:;938:;939:;940:;941:;942:;943:;944:;945:;946:;947:;948:;\
    949:;950:;951:;952:;953:;954:;955:;956:;957:;958:;959:;960:;961:;962:;963:;964:;965:;966:;\
    967:;968:;969:;970:;971:;972:;973:;974:;975:;976:;918:1;919:1;207:00;458:00;920:1;921:1;27\
    3:001;521:001;802:00;922:1;678:00;924:1;923:1;925:1;926:1;928:1;927:1;929:1;946:1;945:1;94\
    7:1;949:1;950:1;948:1;951:1;953:1;952:1;954:1;955:1;957:1;958:1;956:1;959:1;931:1;930:1;93\
    2:1;935:1;933:1;934:1;936:1;938:1;937:1;939:1;940:1;943:1;941:1;942:1;944:1;961:1;960:1;96\
    2:1;965:1;966:1;963:1;964:1;967:1;969:1;968:1;970:1;971:1;974:1;975:1;972:1;973:1;976:1;97\
    7:;977:1;978:;979:;979:1;980:;980:1;981:;981:1;982:;983:;984:;984:1;985:;985:1;986:;987:;9\
    88:;989:;990:;991:;992:;993:;994:;995:;996:;997:;998:;999:;1000:;1001:;1002:;987:1;986:1;9\
    88:1;991:1;989:1;990:1;993:1;992:1;995:1;994:1;996:1;997:1;1000:1;998:1;999:1;1002:1;1001:\
    1;1003:;1003:1;1004:;1005:;1006:;1005:1;1006:1;1007:;1007:1;1008:;1008:1;1009:;1010:;1011:\
    \x3b1012:;1011:1;1012:1;1013:;1013:1"
/-- The recorded number of reversed routes for row 011. -/
def RouteRow011Reversals : ℕ := 8079664520170762876748706656755930014746623

/-- The route validity condition for a column of row 011. -/
abbrev RouteRow011Check (j : Fin 265) : Prop :=
  let route := (RouteRow011[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow011Reversals j.val == 1)
    (11, 0 + j.val) = true

theorem RouteRow011OK : ∀ j : Fin 265, RouteRow011Check j :=
  Scan338345.checkRow (w := 265) RouteRow011 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow011Reversals j == 1)
    (11, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "10:;12:1;16:10;28:101;34:01;146:;402:;148:\
    1;404:1;648:;773:;895:;1014:;1015:;1016:;1017:;777:10;898:10;1018:;1019:;152:10;408:10;168\
    :101;422:101;652:10;1020:;1021:;1022:;1023:;1024:;1025:;1026:;1027:;1028:;1020:0;1029:;779\
    :0;900:0;159:0;413:0;1030:;1031:;173:01;426:01;655:0;1032:;1033:;1034:;1035:;1036:;1037:;1\
    038:;1039:;1040:;1041:;1042:;1043:;1044:;1045:;1046:;1047:;1048:;1049:;1050:;1051:;1052:;1\
    053:;204:100;455:100;1054:;1055:;1056:;1057:;799:100;920:100;268:000;517:000;675:100;1058:\
    \x3b1059:;1060:;1061:;1062:;1063:;1064:;1065:;1066:;1067:;1068:;1069:;1070:;1071:;1072:;10\
    73:;1074:;1075:;1076:;1077:;1078:;1079:;1080:;1081:;1082:;1083:;1084:;1085:;1086:;1087:;10\
    88:;1089:;1090:;1091:;1092:;1093:;1094:;1095:;1096:;1097:;1098:;1099:;1100:;1101:;1102:;11\
    03:;1104:;1105:;1106:;1107:;1108:;1109:;1110:;1111:;1112:;1113:;202:00;453:00;1054:00;1114\
    :;265:001;515:001;797:00;918:00;673:00;1115:;1116:;1117:;1118:;1119:;1120:;1121:;1122:;112\
    3:;1124:;1125:;1126:;1127:;1128:;1129:;1130:;1131:;1132:;1133:;1134:;1135:;1136:;1137:;113\
    8:;1139:;1140:;1141:;1142:;1143:;1144:;1145:;1146:;1147:;1148:;1149:;1150:;1151:;1152:;115\
    3:;1154:;1155:;1156:;1157:;1158:;1159:;1160:;1161:;1162:;1163:;1164:;1165:;1166:;1167:;116\
    8:;1169:;1170:;1171:;1172:;1173:;1174:;1175:;1176:;1177:;1178:;1179:;1180:;1181:;1182:;118\
    3:;1184:;1185:;1186:;1187:;1188:;1189:;1190:;1191:;1192:;1193:;1194:;1195:;1196:;1197:;119\
    8:;1199:;1200:;1201:;1202:;1203:;1204:;1205:;1206:;1207:;1208:;1209:;1210:;1211:;1212:;121\
    3:;1214:;1215:;1216:;1217:;1218:;1219:;1220:;1221:;1222:;1223:;1224:;1225:;1226:;1227:;122\
    8:;1229:;1230:;1231:;1232:;1233:;1234:;1235:;1236:"
/-- The recorded number of reversed routes for row 012. -/
def RouteRow012Reversals : ℕ := 10954369955918851016106184806271003625983999

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 265) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow012Reversals j.val == 1)
    (12, 0 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 265, RouteRow012Check j :=
  Scan338345.checkRow (w := 265) RouteRow012 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow012Reversals j == 1)
    (12, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "11:;13:1;17:10;29:101;35:01;147:;403:;149:1;40\
    5:1;649:;774:;896:;1015:;1237:;1017:1;1238:;778:10;899:10;1019:10;1239:;153:10;409:10;169:101;\
    423:101;653:10;1029:101;1240:;1241:;1242:;1243:;1244:;1245:;1246:;1247:;1021:0;1240:0;780:0;90\
    1:0;160:0;414:0;1031:01;1248:;174:01;427:01;656:0;1249:;1250:;1251:;1252:;1253:;1254:;1255:;12\
    56:;1257:;1258:;1259:;1260:;1261:;1262:;1263:;1264:;1265:;1266:;1267:;1268:;1269:;1270:;205:10\
    0;456:100;1114:000;1271:;1057:100;1272:;800:100;921:100;269:000;518:000;676:100;1273:;1274:;12\
    75:;1276:;1277:;1278:;1279:;1280:;1281:;1282:;1283:;1284:;1285:;1286:;1287:;1288:;1289:;1290:;\
    1291:;1292:;1293:;1294:;1295:;1296:;1297:;1298:;1299:;1300:;1301:;1302:;1303:;1304:;1305:;1306\
    :;1307:;1308:;1309:;1310:;1311:;1312:;1313:;1314:;1315:;1316:;1317:;1318:;1319:;1320:;1321:;13\
    22:;1323:;1324:;1325:;1326:;1113:001;1327:;203:00;454:00;1055:00;1271:00;266:001;516:001;798:0\
    0;919:00;674:00;1328:;1329:;1330:;1331:;1332:;1333:;1334:;1335:;1336:;1337:;1338:;1339:;1340:;\
    1341:;1342:;1343:;1344:;1345:;1346:;1347:;1348:;1349:;1350:;1351:;1352:;1353:;1354:;1355:;1356\
    :;1357:;1358:;1359:;1360:;1361:;1362:;1363:;1364:;1365:;1366:;1367:;1368:;1369:;1370:;1371:;13\
    72:;1373:;1374:;1375:;1376:;1377:;1378:;1379:;1380:;1381:;1382:;1383:;1384:;1385:;1386:;1387:;\
    1388:;1389:;1390:;1391:;1392:;1393:;1394:;1395:;1396:;1397:;1398:;1399:;1400:;1401:;1402:;1403\
    :;1404:;1405:;1406:;1407:;1408:;1409:;1410:;1411:;1412:;1413:;1414:;1415:;1416:;1417:;1418:;14\
    19:;1420:;1421:;1422:;1423:;1424:;1425:;1426:;1427:;1428:;1429:;1430:;1431:;1432:;1433:;1434:;\
    1435:;1436:;1437:;1438:;1439:;1440:;1441:;1442:;1443:;1444:;1445:;1446:;1447:;1448:;1449:"
/-- The recorded number of reversed routes for row 013. -/
def RouteRow013Reversals : ℕ := 11134039045653106524817798078047904675094527

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 265) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow013Reversals j.val == 1)
    (13, 0 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 265, RouteRow013Check j :=
  Scan338345.checkRow (w := 265) RouteRow013 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow013Reversals j == 1)
    (13, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block343
end

section
namespace EN.Certificate.ReplayFlagActions.Block343


open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

/-- The flag-action routes for row index 027. -/
def RouteRow027 : Array (Route 2) := doubleRoutes% "21:;40:1;24:10;42:101;103:000;161:;415:;17\
    9:1;431:1;657:;781:;902:;1022:;1241:;1033:1;1250:1;784:10;905:10;1025:10;1244:10;164:10;41\
    8:10;181:101;433:101;660:10;1035:101;1252:101;1450:;1451:;1452:;1453:;1454:;1455:;1456:;10\
    68:0;1283:0;813:0;933:0;221:0;471:0;1141:01;1354:01;301:01;549:01;690:0;1457:;1458:;1459:;\
    1460:;1461:;1462:;1463:;1464:;1465:;1466:;1467:;1468:;1469:;1470:;1471:;1472:;1473:;1474:;\
    1475:;1476:;1477:;1478:;218:100;468:100;1138:000;1351:000;1065:100;1280:100;810:100;930:10\
    0;298:000;546:000;687:100;1479:;1480:;1481:;1482:;1483:;1484:;1485:;1486:;1487:;1488:;1460\
    :101;1489:;1490:;1491:;1492:;1493:;1494:;1495:;1496:;1497:;1498:;1499:;1500:;1501:;1502:;1\
    503:;1504:;1505:;1506:;1507:;1508:;1509:;1510:;1511:;1512:;1513:;1514:;1515:;1516:;1517:;1\
    518:;1519:;1520:;1521:;1522:;1523:;1524:;1525:;1526:;1527:;1528:;1529:;1530:;1531:;1172:00\
    1;1385:001;333:00;581:00;1173:00;1386:00;332:001;580:001;859:001;979:001;736:001;1532:;153\
    3:;1534:;1535:;1536:;1537:;1538:;1539:;1540:;1541:;1542:;1543:;1544:;1545:;1546:;1547:;154\
    8:;1549:;1550:;1551:;1552:;1553:;1554:;1555:;1556:;1557:;1558:;1559:;1560:;1561:;1562:;156\
    3:;1564:;1565:;1566:;1567:;1568:;1569:;1570:;1571:;1572:;1573:;1574:;1575:;1576:;1577:;157\
    8:;1579:;1580:;1581:;1582:;1583:;1584:;1585:;1586:;1587:;1588:;1589:;1555:000;1590:;1591:;\
    1592:;1593:;1594:;1595:;1596:;1597:;1598:;1599:;1600:;1601:;1602:;1603:;1604:;1605:;1606:;\
    1607:;1608:;1609:;1610:;1611:;1612:;1613:;1614:;1615:;1616:;1617:;1618:;1619:;1620:;1621:;\
    1622:;1623:;1624:;1625:;1626:;1627:;1628:;1629:;1630:;1631:;1632:;1633:;1634:;1635:;1636:;\
    1637:;1638:;1639:;1640:;1641:;1642:;1643:;1644:;1645:;1646:;1647:;1648:;1649:;1650:;1651:;\
    1652:"
/-- The recorded number of reversed routes for row 027. -/
def RouteRow027Reversals : ℕ := 3213876088517980562228852266076902070183944832502161800691711

/-- The route validity condition for a column of row 027. -/
abbrev RouteRow027Check (j : Fin 265) : Prop :=
  let route := (RouteRow027[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow027Reversals j.val == 1)
    (27, 0 + j.val) = true

theorem RouteRow027OK : ∀ j : Fin 265, RouteRow027Check j :=
  Scan338345.checkRow (w := 265) RouteRow027 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow027Reversals j == 1)
    (27, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 028. -/
def RouteRow028 : Array (Route 2) := doubleRoutes% "22:;39:1;25:10;44:101;104:01;162:;416:;178\
    :1;430:1;658:;782:;903:;1023:;1242:;1032:1;1249:1;785:10;906:10;1026:10;1245:10;165:10;419\
    :10;183:101;435:101;661:10;1037:101;1254:101;1451:;1653:;1654:;1454:10;1655:;1656:;1657:;1\
    067:0;1282:0;812:0;932:0;220:0;470:0;1139:01;1352:01;299:01;547:01;689:0;1658:;1457:1;1659\
    :;1488:0;1660:;1661:;1662:;1663:;1664:;1665:;1666:;1667:;1668:;1669:;1670:;1671:;1672:;167\
    3:;1674:;1675:;1676:;1677:;223:100;473:100;1140:000;1353:000;1070:100;1285:100;815:100;935\
    :100;300:000;548:000;692:100;1678:;1679:;1680:;1681:;1682:;1683:;1684:;1490:100;1685:;1661\
    :101;1462:101;1686:;1687:;1688:;1689:;1690:;1691:;1692:;1693:;1694:;1695:;1696:;1697:;1698\
    :;1699:;1700:;1701:;1702:;1703:;1704:;1705:;1706:;1707:;1708:;1709:;1710:;1711:;1712:;1713\
    :;1714:;1715:;1716:;1717:;1718:;1719:;1720:;1721:;1722:;1723:;1724:;1725:;1726:;1727:;1728\
    :;1170:001;1383:001;329:00;577:00;1169:00;1382:00;330:001;578:001;857:00;977:00;734:00;172\
    9:;1730:;1731:;1732:;1733:;1734:;1735:;1736:;1737:;1738:;1739:;1740:;1741:;1742:;1743:;174\
    4:;1745:;1746:;1747:;1748:;1749:;1750:;1751:;1586:00;1752:;1753:;1556:01;1754:;1755:;1756:\
    \x3b1757:;1758:;1759:;1760:;1761:;1762:;1763:;1764:;1765:;1766:;1767:;1768:;1769:;1770:;17\
    71:;1772:;1773:;1774:;1775:;1776:;1777:;1778:;1779:;1780:;1753:000;1781:;1782:;1587:001;15\
    57:000;1783:;1784:;1785:;1786:;1787:;1788:;1789:;1790:;1791:;1792:;1793:;1794:;1795:;1796:\
    \x3b1797:;1798:;1799:;1800:;1801:;1802:;1803:;1804:;1805:;1806:;1807:;1808:;1809:;1810:;18\
    11:;1812:;1813:;1814:;1815:;1816:;1817:;1818:;1819:;1820:;1821:;1822:;1823:;1824:;1825:;18\
    26:;1827:;1828:;1829:;1830:;1831:;1832:;1833:;1834:;1835:;1836:;1837:;1838:;1839:;1840:;18\
    41:;1842:;1843:;1844:;1845:"
/-- The recorded number of reversed routes for row 028. -/
def RouteRow028Reversals : ℕ := 5021681389151169565316159700846032655094133358522133766995967

/-- The route validity condition for a column of row 028. -/
abbrev RouteRow028Check (j : Fin 265) : Prop :=
  let route := (RouteRow028[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow028Reversals j.val == 1)
    (28, 0 + j.val) = true

theorem RouteRow028OK : ∀ j : Fin 265, RouteRow028Check j :=
  Scan338345.checkRow (w := 265) RouteRow028 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow028Reversals j == 1)
    (28, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 029. -/
def RouteRow029 : Array (Route 2) := doubleRoutes% "23:;41:1;26:10;45:101;105:01;163:;417:;180\
    :1;432:1;659:;783:;904:;1024:;1243:;1034:1;1251:1;786:10;907:10;1027:10;1246:10;166:10;420\
    :10;184:101;436:101;662:10;1038:101;1255:101;1452:;1654:;1846:;1455:10;1656:10;1847:;1848:\
    \x3b1069:0;1284:0;814:0;934:0;222:0;472:0;1142:01;1355:01;302:01;550:01;691:0;1659:1;1459:\
    1;1849:;1489:0;1850:;1686:0;1851:;1852:;1853:;1854:;1855:;1856:;1857:;1858:;1859:;1860:;18\
    61:;1862:;1863:;1864:;1865:;1866:;224:100;474:100;1143:000;1356:000;1071:100;1286:100;816:\
    100;936:100;303:000;551:000;693:100;1867:;1868:;1869:;1870:;1871:;1872:;1873:;1491:100;187\
    4:;1662:101;1463:101;1851:101;1688:100;1875:;1876:;1877:;1878:;1879:;1880:;1881:;1882:;188\
    3:;1884:;1885:;1886:;1887:;1888:;1889:;1890:;1891:;1892:;1893:;1894:;1895:;1896:;1897:;189\
    8:;1899:;1900:;1901:;1902:;1903:;1904:;1905:;1906:;1907:;1908:;1909:;1910:;1911:;1912:;191\
    3:;1914:;1915:;1175:001;1388:001;334:00;582:00;1174:00;1387:00;335:001;583:001;860:00;980:\
    00;737:00;1916:;1917:;1918:;1919:;1920:;1921:;1922:;1923:;1924:;1925:;1926:;1927:;1928:;19\
    29:;1930:;1931:;1932:;1933:;1934:;1935:;1936:;1937:;1938:;1590:00;1754:01;1783:00;1559:01;\
    1939:;1940:;1941:;1942:;1943:;1944:;1945:;1946:;1947:;1948:;1949:;1950:;1951:;1952:;1953:;\
    1954:;1955:;1956:;1957:;1958:;1959:;1960:;1961:;1962:;1963:;1964:;1965:;1755:000;1784:001;\
    1966:;1591:001;1560:000;1940:000;1967:;1968:;1969:;1970:;1971:;1972:;1973:;1974:;1975:;197\
    6:;1977:;1978:;1979:;1980:;1981:;1982:;1983:;1984:;1985:;1986:;1987:;1988:;1989:;1990:;199\
    1:;1992:;1993:;1994:;1995:;1996:;1997:;1998:;1999:;2000:;2001:;2002:;2003:;2004:;2005:;200\
    6:;2007:;2008:;2009:;2010:;2011:;2012:;2013:;2014:;2015:;2016:;2017:;2018:;2019:;2020:;202\
    1:;2022:;2023:;2024:;2025:;2026:;2027:;2028:"
/-- The recorded number of reversed routes for row 029. -/
def RouteRow029Reversals : ℕ := 11851168077813094865104565313886190548486607690878380457066495

/-- The route validity condition for a column of row 029. -/
abbrev RouteRow029Check (j : Fin 265) : Prop :=
  let route := (RouteRow029[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow029Reversals j.val == 1)
    (29, 0 + j.val) = true

theorem RouteRow029OK : ∀ j : Fin 265, RouteRow029Check j :=
  Scan338345.checkRow (w := 265) RouteRow029 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow029Reversals j == 1)
    (29, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 033. -/
def RouteRow033 : Array (Route 2) := doubleRoutes% "27:;43:1;27:10;43:101;102:01;167:;421:;182\
    :1;434:1;663:;787:;908:;1028:;1247:;1036:1;1253:1;787:10;908:10;1028:10;1247:10;167:10;421\
    :10;182:101;434:101;663:10;1036:101;1253:101;1456:;1657:;1848:;1456:10;1657:10;1848:10;202\
    9:;1066:0;1281:0;811:0;931:0;219:0;469:0;1137:01;1350:01;297:01;545:01;688:0;1660:1;1461:1\
    \x3b1850:1;1487:0;2030:;1685:0;1874:0;2031:;2032:;2033:;2034:;2035:;2036:;2037:;2038:;2039\
    :;2040:;2041:;2042:;2043:;2044:;2045:;219:100;469:100;1137:000;1350:000;1066:100;1281:100;\
    811:100;931:100;297:000;545:000;688:100;2033:10;2034:10;2035:10;2031:10;2032:10;2036:10;20\
    37:10;1487:100;2030:10;1660:101;1461:101;1850:101;1685:100;1874:100;2041:10;2042:10;2043:1\
    0;2038:10;2039:10;2040:10;2044:10;2045:10;2046:;2047:;2046:10;2047:10;2048:;2049:;2049:10;\
    2050:;2051:;2052:;2053:;2054:;2055:;2056:;2057:;2053:10;2054:10;2050:10;2051:10;2052:10;20\
    55:10;2057:10;2056:10;2058:;2059:;2060:;2058:10;2059:10;2060:10;2061:;2062:;2062:10;1171:0\
    01;1384:001;331:00;579:00;1171:00;1384:00;331:001;579:001;858:00;978:00;735:00;2063:;2064:\
    \x3b2065:;2066:;2067:;2068:;2069:;2066:10;2067:10;2063:10;2064:10;2065:10;2068:10;2069:10;\
    2070:;2071:;2072:;2070:10;2071:10;2072:10;2073:;2074:;2075:;1588:00;1751:01;1782:00;1554:0\
    1;1938:01;1966:00;2076:;2077:;2078:;2079:;2080:;2081:;2082:;2083:;2084:;2085:;2086:;2087:;\
    2088:;2089:;2090:;2091:;2092:;2093:;2094:;2095:;2096:;2097:;2098:;2099:;2100:;1751:000;178\
    2:001;2075:10;1588:001;1554:000;1938:000;1966:001;2086:10;2087:10;2088:10;2084:10;2085:10;\
    2089:10;2090:10;2091:10;2079:10;2080:10;2076:10;2077:10;2078:10;2081:10;2082:10;2083:10;20\
    95:10;2096:10;2097:10;2092:10;2093:10;2094:10;2098:10;2099:10;2100:10;2101:;2102:;2101:10;\
    2102:10;2103:;2104:;2104:10;2105:;2106:;2107:;2108:;2109:;2110:;2111:;2112:;2113:;2114:;21\
    09:10;2110:10;2106:10;2107:10;2108:10;2111:10;2113:10;2112:10;2114:10;2115:;2116:;2117:;21\
    15:10;2116:10;2117:10;2118:;2119:;2119:10;2120:"
/-- The recorded number of reversed routes for row 033. -/
def RouteRow033Reversals : ℕ := 24706672436374750099320795817337213650648731650676839843627007

/-- The route validity condition for a column of row 033. -/
abbrev RouteRow033Check (j : Fin 265) : Prop :=
  let route := (RouteRow033[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow033Reversals j.val == 1)
    (33, 0 + j.val) = true

theorem RouteRow033OK : ∀ j : Fin 265, RouteRow033Check j :=
  Scan338345.checkRow (w := 265) RouteRow033 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow033Reversals j == 1)
    (33, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block343
end

section
namespace EN.Certificate.ReplayFlagActions.Block343


open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

/-- The flag-action routes for row index 052. -/
def RouteRow052 : Array (Route 2) := doubleRoutes% "46:;47:1;64:10;73:001;71:000;185:;437:;186\
    :1;438:1;664:;788:;909:;1039:;1256:;1040:1;1257:1;806:10;926:10;1061:10;1276:10;214:10;464\
    :10;278:101;526:101;683:10;1118:101;1331:101;1464:;1663:;1852:;1482:10;1681:10;1870:10;203\
    1:;1062:0;1277:0;807:0;927:0;215:0;465:0;1120:01;1333:01;280:01;528:01;684:0;1664:1;1465:1\
    \x3b1853:1;1483:0;2032:1;1682:0;1871:0;2121:;2122:;2123:;2124:;2125:;2126:;2127:;2128:;212\
    9:;2130:;2131:;2132:;2133:;2134:;2135:;282:100;530:100;1081:000;1296:000;1122:100;1335:100\
    \x3b826:000;946:000;234:000;484:000;703:000;2136:;2137:;2138:;2139:;2140:;2141:;2142:;1539\
    :100;2066:101;1732:101;1535:101;1919:101;1736:100;1923:100;2143:;2144:;2145:;2146:;2147:;2\
    148:;2149:;2150:;2151:;2152:;2153:;2154:;2155:;2156:;2157:;2158:;2159:;2160:;2161:;2162:;2\
    163:;2164:;2165:;2166:;2167:;2168:;2169:;2170:;2171:;2172:;2173:;2174:;2175:;2176:;2177:;2\
    178:;2179:;2180:;2181:;2182:;1083:001;1298:001;287:00;535:00;1127:00;1340:00;236:001;486:0\
    01;828:001;948:001;705:001;2183:;2184:;2185:;2140:0;2186:;2187:;2188:;2189:;2190:;2191:;21\
    92:;2193:;2152:000;2194:;2195:;2196:;2197:;2198:;2199:;2200:;2201:;2202:;2068:01;1544:00;1\
    734:01;1741:00;1537:01;1921:01;1928:00;2203:;2204:;2205:;2206:;2207:;2208:;2209:;2210:;221\
    1:;2212:;2213:;2214:;2215:;2216:;2217:;2218:;2219:;2220:;2221:;2222:;2223:;2224:;2225:;222\
    6:;2227:;1698:000;1700:001;2047:000;1503:001;1501:000;1885:000;1887:001;2228:;2229:;2230:;\
    2231:;2232:;2233:;2234:;2235:;2236:;2237:;2238:;2239:;2240:;2241:;2242:;2243:;2244:;2245:;\
    2246:;2247:;2248:;2249:;2250:;2251:;2252:;2253:;2254:;2255:;2256:;2257:;2258:;2259:;2260:;\
    2261:;2262:;2263:;2264:;2265:;2266:;2267:;2268:;2269:;2270:;2271:;2272:;2273:;2274:;2275:;\
    2276:;2277:;2278:;2279:;2280:;2281:;2282:;2283:;2284:;2285:;2286:;2287:;2288:"
/-- The recorded number of reversed routes for row 052. -/
def RouteRow052Reversals : ℕ := 25510141458551059050615513141728999375221902134534262099017727

/-- The route validity condition for a column of row 052. -/
abbrev RouteRow052Check (j : Fin 265) : Prop :=
  let route := (RouteRow052[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow052Reversals j.val == 1)
    (52, 0 + j.val) = true

theorem RouteRow052OK : ∀ j : Fin 265, RouteRow052Check j :=
  Scan338345.checkRow (w := 265) RouteRow052 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow052Reversals j == 1)
    (52, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 054. -/
def RouteRow054 : Array (Route 2) := doubleRoutes% "48:;48:1;61:0;74:001;74:000;187:;439:;187:\
    1;439:1;665:;789:;910:;1041:;1258:;1041:1;1258:1;803:10;923:10;1058:10;1273:10;211:10;461:\
    10;276:101;524:101;680:10;1116:101;1329:101;1466:;1665:;1854:;1479:10;1678:10;1867:10;2033\
    :;1058:0;1273:0;803:0;923:0;211:0;461:0;1116:01;1329:01;276:01;524:01;680:0;1665:1;1466:1;\
    1854:1;1479:0;2033:1;1678:0;1867:0;2123:;2123:1;2289:;2290:;2291:;2290:1;2291:1;2292:;2292\
    :1;2293:;2294:;2295:;2296:;2295:1;2296:1;285:100;533:100;1084:000;1299:000;1125:100;1338:1\
    00;829:000;949:000;237:000;487:000;706:000;2297:;2298:;2299:;2136:10;2184:101;2300:;2301:;\
    1542:100;2064:101;1730:101;1533:101;1917:101;1739:100;1926:100;2302:;2303:;2304:;2305:;230\
    6:;2307:;2308:;2309:;2310:;2192:00;2311:;2155:001;2312:;2313:;2314:;2315:;2316:;2317:;2318\
    :;2319:;2320:;2321:;2322:;2323:;2324:;2325:;2326:;2327:;2328:;2329:;2330:;2331:;2332:;2333\
    :;2334:;2335:;2336:;2337:;2338:;2339:;1084:001;1299:001;285:00;533:00;1125:00;1338:00;237:\
    001;487:001;829:001;949:001;706:001;2298:1;2297:0;2299:1;2136:0;2300:1;2184:01;2301:1;2192\
    :100;2310:1;2311:1;2312:1;2313:1;2155:000;2314:1;2316:1;2315:1;2317:1;2318:1;2320:1;2321:1\
    \x3b2319:1;2322:1;2064:01;1542:00;1730:01;1739:00;1533:01;1917:01;1926:00;2303:1;2302:1;23\
    04:1;2305:1;2308:1;2306:1;2307:1;2309:1;2324:1;2323:1;2325:1;2328:1;2329:1;2326:1;2327:1;2\
    330:1;2332:1;2331:1;2333:1;2334:1;2337:1;2338:1;2335:1;2336:1;2339:1;1701:000;1701:001;204\
    8:000;1504:001;1504:000;1888:000;1888:001;2340:;2340:1;2341:;2342:;2343:;2343:1;2344:;2344\
    :1;2345:;2346:;2347:;2348:;2349:;2350:;2351:;2352:;2353:;2354:;2355:;2356:;2357:;2358:;235\
    9:;2360:;2361:;2346:1;2345:1;2347:1;2350:1;2348:1;2349:1;2352:1;2351:1;2354:1;2353:1;2355:\
    1;2356:1;2359:1;2357:1;2358:1;2361:1;2360:1;2362:;2362:1;2363:;2364:;2365:;2364:1;2365:1;2\
    366:;2366:1;2367:;2367:1;2368:;2369:;2370:;2371:;2370:1;2371:1;2372:;2372:1"
/-- The recorded number of reversed routes for row 054. -/
def RouteRow054Reversals : ℕ := 25510141458551060856975874222722150352870919444265085045833727

/-- The route validity condition for a column of row 054. -/
abbrev RouteRow054Check (j : Fin 265) : Prop :=
  let route := (RouteRow054[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow054Reversals j.val == 1)
    (54, 0 + j.val) = true

theorem RouteRow054OK : ∀ j : Fin 265, RouteRow054Check j :=
  Scan338345.checkRow (w := 265) RouteRow054 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow054Reversals j == 1)
    (54, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 055. -/
def RouteRow055 : Array (Route 2) := doubleRoutes% "49:;51:1;62:10;70:001;72:000;188:;440:;190\
    :1;442:1;666:;790:;911:;1042:;1259:;1044:1;1261:1;804:10;924:10;1059:10;1274:10;212:10;462\
    :10;275:101;523:101;681:10;1115:101;1328:101;1467:;1666:;1855:;1480:10;1679:10;1868:10;203\
    4:;1063:0;1278:0;808:0;928:0;216:0;466:0;1119:01;1332:01;279:01;527:01;685:0;1668:1;1469:1\
    \x3b1857:1;1484:0;2036:1;1683:0;1872:0;2124:;2126:1;2290:;2373:;2374:;2375:;2376:;2377:;23\
    78:;2379:;2380:;2381:;2382:;2383:;2384:;284:100;532:100;1082:000;1297:000;1124:100;1337:10\
    0;827:000;947:000;235:000;485:000;704:000;2298:10;2385:;2386:;2137:10;2183:101;2387:;2388:\
    \x3b1541:100;2063:101;1729:101;1532:101;1916:101;1738:100;1925:100;2389:;2390:;2391:;2392:\
    \x3b2393:;2394:;2395:;2396:;2397:;2190:00;2398:;2151:001;2310:001;2399:;2400:;2401:;2402:;\
    2403:;2404:;2405:;2406:;2407:;2408:;2409:;2410:;2411:;2412:;2413:;2414:;2415:;2416:;2417:;\
    2418:;2419:;2420:;2421:;2422:;2423:;2424:;2425:;1080:001;1295:001;283:00;531:00;1123:00;13\
    36:00;233:001;483:001;825:001;945:001;702:001;2387:0;2300:0;2426:;2141:0;2427:;2186:01;242\
    8:;2191:100;2398:000;2429:;2311:000;2430:;2153:000;2431:;2432:;2433:;2434:;2435:;2436:;243\
    7:;2438:;2439:;2067:01;1540:00;1733:01;1737:00;1536:01;1920:01;1924:00;2440:;2441:;2442:;2\
    443:;2444:;2445:;2446:;2447:;2448:;2449:;2450:;2451:;2452:;2453:;2454:;2455:;2456:;2457:;2\
    458:;2459:;2460:;2461:;2462:;2463:;2464:;1699:000;1697:001;2046:001;1500:001;1502:000;1886\
    :000;1884:001;2465:;2466:;2467:;2468:;2469:;2470:;2471:;2472:;2473:;2474:;2475:;2476:;2477\
    :;2478:;2479:;2480:;2481:;2482:;2483:;2484:;2485:;2486:;2487:;2488:;2489:;2490:;2491:;2492\
    :;2493:;2494:;2495:;2496:;2497:;2498:;2499:;2500:;2501:;2502:;2503:;2504:;2505:;2506:;2507\
    :;2508:;2509:;2510:;2511:;2512:;2513:;2514:;2515:;2516:;2517:;2518:;2519:;2520:;2521:;2522\
    :;2523:;2524:;2525:"
/-- The recorded number of reversed routes for row 055. -/
def RouteRow055Reversals : ℕ := 25510141458551075140603173881606554916404356218882632680734719

/-- The route validity condition for a column of row 055. -/
abbrev RouteRow055Check (j : Fin 265) : Prop :=
  let route := (RouteRow055[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow055Reversals j.val == 1)
    (55, 0 + j.val) = true

theorem RouteRow055OK : ∀ j : Fin 265, RouteRow055Check j :=
  Scan338345.checkRow (w := 265) RouteRow055 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow055Reversals j == 1)
    (55, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 056. -/
def RouteRow056 : Array (Route 2) := doubleRoutes% "50:;52:1;63:10;76:001;75:000;189:;441:;191\
    :1;443:1;667:;791:;912:;1043:;1260:;1045:1;1262:1;805:10;925:10;1060:10;1275:10;213:10;463\
    :10;277:101;525:101;682:10;1117:101;1330:101;1468:;1667:;1856:;1481:10;1680:10;1869:10;203\
    5:;1064:0;1279:0;809:0;929:0;217:0;467:0;1121:01;1334:01;281:01;529:01;686:0;1669:1;1470:1\
    \x3b1858:1;1485:0;2037:1;1684:0;1873:0;2125:;2127:1;2291:;2374:;2526:;2376:1;2527:;2528:;2\
    529:;2530:;2531:;2532:;2533:;2534:;2535:;286:100;534:100;1085:000;1300:000;1126:100;1339:1\
    00;830:000;950:000;238:000;488:000;707:000;2299:10;2386:10;2536:;2138:10;2185:101;2426:101\
    \x3b2537:;1543:100;2065:101;1731:101;1534:101;1918:101;1740:100;1927:100;2538:;2539:;2540:\
    \x3b2541:;2542:;2543:;2544:;2545:;2400:001;2194:00;2431:00;2157:001;2314:001;2546:;2547:;2\
    548:;2549:;2550:;2551:;2552:;2553:;2554:;2555:;2556:;2557:;2558:;2559:;2560:;2561:;2562:;2\
    563:;2564:;2565:;2566:;2567:;2568:;2569:;2570:;2571:;2572:;1086:001;1301:001;288:00;536:00\
    \x3b1128:00;1341:00;239:001;489:001;831:001;951:001;708:001;2388:0;2301:0;2537:0;2142:0;24\
    28:01;2188:01;2573:;2193:100;2399:000;2430:100;2313:000;2574:;2156:000;2546:000;2575:;2576\
    :;2577:;2578:;2579:;2580:;2581:;2582:;2069:01;1545:00;1735:01;1742:00;1538:01;1922:01;1929\
    :00;2583:;2584:;2585:;2586:;2587:;2588:;2589:;2590:;2591:;2592:;2593:;2594:;2595:;2596:;25\
    97:;2598:;2599:;2600:;2601:;2602:;2603:;2604:;2605:;2606:;2607:;1702:000;1703:001;2049:000\
    \x3b1506:001;1505:000;1889:000;1890:001;2608:;2609:;2610:;2611:;2612:;2613:;2614:;2615:;26\
    16:;2617:;2618:;2619:;2620:;2621:;2622:;2623:;2624:;2625:;2626:;2627:;2628:;2629:;2630:;26\
    31:;2632:;2633:;2634:;2635:;2636:;2637:;2638:;2639:;2640:;2641:;2642:;2643:;2644:;2645:;26\
    46:;2647:;2648:;2649:;2650:;2651:;2652:;2653:;2654:;2655:;2656:;2657:;2658:;2659:;2660:;26\
    61:;2662:;2663:;2664:;2665:;2666:;2667:;2668:"
/-- The recorded number of reversed routes for row 056. -/
def RouteRow056Reversals : ℕ := 25510141458551172416453729872191036558484472304911338363158527

/-- The route validity condition for a column of row 056. -/
abbrev RouteRow056Check (j : Fin 265) : Prop :=
  let route := (RouteRow056[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow056Reversals j.val == 1)
    (56, 0 + j.val) = true

theorem RouteRow056OK : ∀ j : Fin 265, RouteRow056Check j :=
  Scan338345.checkRow (w := 265) RouteRow056 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow056Reversals j == 1)
    (56, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block343
end

section
namespace EN.Certificate.ReplayFlagActions.Block343


open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

/-- The flag-action routes for row index 059. -/
def RouteRow059 : Array (Route 2) := doubleRoutes% "53:;54:1;68:10;109:101;111:01;192:;444:;19\
    3:1;445:1;668:;792:;913:;1046:;1263:;1047:1;1264:1;820:10;940:10;1075:10;1290:10;228:10;47\
    8:10;307:101;555:101;697:10;1147:101;1360:101;1471:;1670:;1859:;1495:10;1692:10;1879:10;20\
    38:;1076:0;1291:0;821:0;941:0;229:0;479:0;1149:01;1362:01;309:01;557:01;698:0;1671:1;1472:\
    1;1860:1;1496:0;2039:1;1693:0;1880:0;2128:;2129:1;2292:;2377:;2528:;2378:1;2529:1;2669:;26\
    70:;2671:;2672:;2673:;2674:;2675:;2676:;344:100;592:100;1202:000;1415:000;1184:100;1397:10\
    0;866:100;986:100;362:000;610:000;743:100;2305:10;2392:10;2541:10;2146:10;2206:101;2443:10\
    1;2586:101;1600:100;2079:101;1759:101;1564:101;1944:101;1793:100;1976:100;2677:;2678:;2679\
    :;2680:;2681:;2682:;2683:;2684:;2493:001;2241:00;2478:00;2256:001;2350:00;2621:00;2636:001\
    \x3b2685:;2686:;2687:;2688:;2689:;2690:;2691:;2692:;2693:;2694:;2695:;2696:;2697:;2698:;26\
    99:;2700:;2701:;2702:;2703:;2704:;2705:;2706:;2707:;2708:;2709:;1204:001;1417:001;349:00;5\
    97:00;1189:00;1402:00;364:001;612:001;871:00;991:00;748:00;2393:0;2306:0;2542:0;2147:0;244\
    5:01;2208:01;2588:01;2236:100;2491:000;2473:100;2345:100;2616:100;2254:000;2634:000;2710:;\
    2711:;2712:;2713:;2714:;2715:;2716:;2717:;2081:01;1605:00;1761:01;1798:00;1566:01;1946:01;\
    1981:00;2718:;2719:;2720:;2681:0;2721:;2722:;2723:;2724:;2725:;2726:;2727:;2728:;2729:;273\
    0:;2731:;2732:;2733:;2734:;2735:;2736:;2737:;2738:;2739:;2740:;2741:;1811:000;1813:001;210\
    2:000;1620:001;1618:000;1994:000;1996:001;2742:;2743:;2744:;2745:;2746:;2747:;2748:;2749:;\
    2750:;2751:;2752:;2753:;2754:;2755:;2756:;2757:;2758:;2759:;2760:;2761:;2762:;2763:;2764:;\
    2765:;2766:;2767:;2755:00;2768:;2769:;2770:;2771:;2772:;2773:;2774:;2775:;2776:;2777:;2778\
    :;2779:;2780:;2781:;2782:;2783:;2784:;2785:;2786:;2787:;2788:;2789:;2790:;2791:;2792:;2793\
    :;2794:;2795:;2796:;2797:;2798:;2799:;2800:;2801:"
/-- The recorded number of reversed routes for row 059. -/
def RouteRow059Reversals : ℕ :=
    (certificateNumeral% "172543661220778245330037058366894270746189033986637616473766697002598\
    3")

/-- The route validity condition for a column of row 059. -/
abbrev RouteRow059Check (j : Fin 265) : Prop :=
  let route := (RouteRow059[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow059Reversals j.val == 1)
    (59, 0 + j.val) = true

theorem RouteRow059OK : ∀ j : Fin 265, RouteRow059Check j :=
  Scan338345.checkRow (w := 265) RouteRow059 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow059Reversals j == 1)
    (59, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 061. -/
def RouteRow061 : Array (Route 2) := doubleRoutes% "55:;55:1;69:0;112:101;112:01;194:;446:;194\
    :1;446:1;669:;793:;914:;1048:;1265:;1048:1;1265:1;822:10;942:10;1077:10;1292:10;230:10;480\
    :10;310:101;558:101;699:10;1150:101;1363:101;1473:;1672:;1861:;1497:10;1694:10;1881:10;204\
    0:;1077:0;1292:0;822:0;942:0;230:0;480:0;1150:01;1363:01;310:01;558:01;699:0;1672:1;1473:1\
    \x3b1861:1;1497:0;2040:1;1694:0;1881:0;2130:;2130:1;2293:;2379:;2530:;2379:1;2530:1;2671:;\
    2671:1;2802:;2803:;2804:;2805:;2804:1;2805:1;350:100;598:100;1208:000;1421:000;1190:100;14\
    03:100;872:100;992:100;368:000;616:000;749:100;2307:10;2394:10;2543:10;2148:10;2209:101;24\
    46:101;2589:101;1606:100;2082:101;1762:101;1567:101;1947:101;1799:100;1982:100;2806:;2807:\
    \x3b2808:;2682:10;2723:101;2809:;2810:;2811:;2497:001;2242:00;2479:00;2260:001;2351:00;262\
    2:00;2640:001;2812:;2813:;2814:;2815:;2816:;2817:;2818:;2819:;2820:;2821:;2822:;2823:;2824\
    :;2825:;2826:;2827:;2828:;2829:;2830:;2831:;2832:;2833:;2834:;2835:;2836:;1208:001;1421:00\
    1;350:00;598:00;1190:00;1403:00;368:001;616:001;872:00;992:00;749:00;2394:0;2307:0;2543:0;\
    2148:0;2446:01;2209:01;2589:01;2242:100;2497:000;2479:100;2351:100;2622:100;2260:000;2640:\
    000;2813:1;2812:1;2814:1;2815:1;2817:1;2818:1;2816:1;2819:1;2082:01;1606:00;1762:01;1799:0\
    0;1567:01;1947:01;1982:00;2807:1;2806:1;2808:1;2682:0;2810:1;2723:01;2809:0;2811:1;2821:1;\
    2820:1;2822:1;2825:1;2826:1;2823:1;2824:1;2827:1;2829:1;2828:1;2830:1;2831:1;2834:1;2835:1\
    \x3b2832:1;2833:1;2836:1;1817:000;1817:001;2105:000;1624:001;1624:000;2000:000;2000:001;28\
    37:;2837:1;2838:;2839:;2840:;2840:1;2841:;2841:1;2756:100;2842:;2843:;2844:;2845:;2773:000\
    \x3b2846:;2847:;2848:;2849:;2850:;2851:;2852:;2853:;2854:;2855:;2856:;2842:1;2756:00;2843:\
    1;2773:001;2844:1;2845:1;2847:1;2846:1;2849:1;2848:1;2850:1;2851:1;2854:1;2852:1;2853:1;28\
    56:1;2855:1;2857:;2857:1;2858:;2859:;2860:;2859:1;2860:1;2861:;2861:1;2862:;2862:1;2863:;2\
    864:;2865:;2866:;2865:1;2866:1;2867:;2867:1"
/-- The recorded number of reversed routes for row 061. -/
def RouteRow061Reversals : ℕ :=
    (certificateNumeral% "862740016559991321461851872658638761455991105678074333535797125526323\
    1")

/-- The route validity condition for a column of row 061. -/
abbrev RouteRow061Check (j : Fin 265) : Prop :=
  let route := (RouteRow061[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow061Reversals j.val == 1)
    (61, 0 + j.val) = true

theorem RouteRow061OK : ∀ j : Fin 265, RouteRow061Check j :=
  Scan338345.checkRow (w := 265) RouteRow061 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow061Reversals j == 1)
    (61, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 062. -/
def RouteRow062 : Array (Route 2) := doubleRoutes% "56:;56:1;65:0;107:101;107:01;195:;447:;195\
    :1;447:1;670:;794:;915:;1049:;1266:;1049:1;1266:1;817:10;937:10;1072:10;1287:10;225:10;475\
    :10;305:101;553:101;694:10;1145:101;1358:101;1474:;1673:;1862:;1492:10;1689:10;1876:10;204\
    1:;1072:0;1287:0;817:0;937:0;225:0;475:0;1145:01;1358:01;305:01;553:01;694:0;1673:1;1474:1\
    \x3b1862:1;1492:0;2041:1;1689:0;1876:0;2131:;2131:1;2294:;2380:;2531:;2380:1;2531:1;2672:;\
    2672:1;2803:;2868:;2869:;2870:;2869:1;2870:1;347:100;595:100;1205:000;1418:000;1187:100;14\
    00:100;869:100;989:100;365:000;613:000;746:100;2302:10;2389:10;2538:10;2143:10;2204:101;24\
    41:101;2584:101;1603:100;2077:101;1757:101;1562:101;1942:101;1796:100;1979:100;2871:;2872:\
    \x3b2873:;2677:10;2719:101;2806:10;2874:;2875:;2494:001;2239:00;2476:00;2257:001;2348:00;2\
    619:00;2637:001;2876:;2877:;2878:;2879:;2880:;2881:;2882:;2883:;2884:;2885:;2886:;2887:;28\
    88:;2889:;2890:;2891:;2892:;2893:;2894:;2895:;2896:;2897:;2898:;2899:;2900:;1205:001;1418:\
    001;347:00;595:00;1187:00;1400:00;365:001;613:001;869:00;989:00;746:00;2389:0;2302:0;2538:\
    0;2143:0;2441:01;2204:01;2584:01;2239:100;2494:000;2476:100;2348:100;2619:100;2257:000;263\
    7:000;2877:1;2876:1;2878:1;2879:1;2881:1;2882:1;2880:1;2883:1;2077:01;1603:00;1757:01;1796\
    :00;1562:01;1942:01;1979:00;2872:1;2871:0;2873:1;2677:0;2874:1;2719:01;2806:0;2875:1;2885:\
    1;2884:1;2886:1;2889:1;2890:1;2887:1;2888:1;2891:1;2893:1;2892:1;2894:1;2895:1;2898:1;2899\
    :1;2896:1;2897:1;2900:1;1814:000;1814:001;2103:000;1621:001;1621:000;1997:000;1997:001;290\
    1:;2901:1;2902:;2903:;2904:;2904:1;2905:;2905:1;2753:100;2906:;2907:;2908:;2909:;2770:000;\
    2844:100;2910:;2911:;2912:;2913:;2914:;2915:;2916:;2917:;2918:;2919:;2906:1;2753:00;2907:1\
    \x3b2770:001;2908:1;2909:1;2910:1;2844:00;2912:1;2911:1;2913:1;2914:1;2917:1;2915:1;2916:1\
    \x3b2919:1;2918:1;2920:;2920:1;2921:;2922:;2923:;2922:1;2923:1;2924:;2924:1;2925:;2925:1;2\
    926:;2927:;2928:;2929:;2928:1;2929:1;2930:;2930:1"
/-- The recorded number of reversed routes for row 062. -/
def RouteRow062Reversals : ℕ :=
    (certificateNumeral% "119055762963415608054294025608144286241431674797825351745942971773616\
    127")

/-- The route validity condition for a column of row 062. -/
abbrev RouteRow062Check (j : Fin 265) : Prop :=
  let route := (RouteRow062[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow062Reversals j.val == 1)
    (62, 0 + j.val) = true

theorem RouteRow062OK : ∀ j : Fin 265, RouteRow062Check j :=
  Scan338345.checkRow (w := 265) RouteRow062 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow062Reversals j == 1)
    (62, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 063. -/
def RouteRow063 : Array (Route 2) := doubleRoutes% "57:;59:1;66:10;106:101;110:01;196:;448:;19\
    8:1;450:1;671:;795:;916:;1050:;1267:;1052:1;1269:1;818:10;938:10;1073:10;1288:10;226:10;47\
    6:10;304:101;552:101;695:10;1144:101;1357:101;1475:;1674:;1863:;1493:10;1690:10;1877:10;20\
    42:;1078:0;1293:0;823:0;943:0;231:0;481:0;1148:01;1361:01;308:01;556:01;700:0;1676:1;1477:\
    1;1865:1;1498:0;2044:1;1695:0;1882:0;2132:;2134:1;2295:;2381:;2532:;2383:1;2534:1;2673:;26\
    75:1;2804:;2869:;2931:;2932:;2933:;2934:;346:100;594:100;1203:000;1416:000;1186:100;1399:1\
    00;868:100;988:100;363:000;611:000;745:100;2303:10;2390:10;2539:10;2144:10;2203:101;2440:1\
    01;2583:101;1602:100;2076:101;1756:101;1561:101;1941:101;1795:100;1978:100;2872:10;2935:;2\
    936:;2678:10;2718:101;2807:10;2937:;2938:;2490:001;2237:00;2474:00;2253:001;2346:00;2617:0\
    0;2633:001;2939:;2940:;2941:;2942:;2943:;2944:;2945:;2946:;2947:;2948:;2949:;2950:;2951:;2\
    952:;2953:;2954:;2955:;2956:;2957:;2958:;2959:;2960:;2961:;2962:;2963:;1201:001;1414:001;3\
    45:00;593:00;1185:00;1398:00;361:001;609:001;867:00;987:00;744:00;2395:0;2308:0;2544:0;214\
    9:0;2444:01;2207:01;2587:01;2238:100;2492:000;2475:100;2347:100;2618:100;2255:000;2635:000\
    \x3b2964:;2965:;2966:;2967:;2968:;2969:;2970:;2971:;2080:01;1601:00;1760:01;1794:00;1565:0\
    1;1945:01;1977:00;2937:0;2874:0;2972:;2683:0;2973:;2721:01;2810:0;2974:;2975:;2976:;2977:;\
    2978:;2979:;2980:;2981:;2982:;2983:;2984:;2985:;2986:;2987:;2988:;2989:;2990:;2991:;1812:0\
    00;1810:001;2101:001;1617:001;1619:000;1995:000;1993:001;2992:;2993:;2994:;2995:;2996:;299\
    7:;2998:;2999:;2752:100;3000:;3001:;2907:100;3002:;2768:000;2843:100;3003:;3004:;3005:;300\
    6:;3007:;3008:;3009:;3010:;3011:;3012:;3013:;2751:00;3000:00;2767:001;2906:00;3014:;3015:;\
    2842:00;3016:;3017:;3018:;3019:;3020:;3021:;3022:;3023:;3024:;3025:;3026:;3027:;3028:;3029\
    :;3030:;3031:;3032:;3033:;3034:;3035:;3036:;3037:;3038:;3039:;3040:;3041:;3042:;3043:"
/-- The recorded number of reversed routes for row 063. -/
def RouteRow063Reversals : ℕ :=
    (certificateNumeral% "136310181486537851807460574929358070060737904702365075410122727208517\
    631")

/-- The route validity condition for a column of row 063. -/
abbrev RouteRow063Check (j : Fin 265) : Prop :=
  let route := (RouteRow063[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow063Reversals j.val == 1)
    (63, 0 + j.val) = true

theorem RouteRow063OK : ∀ j : Fin 265, RouteRow063Check j :=
  Scan338345.checkRow (w := 265) RouteRow063 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow063Reversals j == 1)
    (63, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block343
end

section
namespace EN.Certificate.ReplayFlagActions.Block343


open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

/-- The flag-action routes for row index 064. -/
def RouteRow064 : Array (Route 2) := doubleRoutes% "58:;60:1;67:10;108:101;113:01;197:;449:;19\
    9:1;451:1;672:;796:;917:;1051:;1268:;1053:1;1270:1;819:10;939:10;1074:10;1289:10;227:10;47\
    7:10;306:101;554:101;696:10;1146:101;1359:101;1476:;1675:;1864:;1494:10;1691:10;1878:10;20\
    43:;1079:0;1294:0;824:0;944:0;232:0;482:0;1151:01;1364:01;311:01;559:01;701:0;1677:1;1478:\
    1;1866:1;1499:0;2045:1;1696:0;1883:0;2133:;2135:1;2296:;2382:;2533:;2384:1;2535:1;2674:;26\
    76:1;2805:;2870:;2932:;3044:;2934:1;3045:;348:100;596:100;1206:000;1419:000;1188:100;1401:\
    100;870:100;990:100;366:000;614:000;747:100;2304:10;2391:10;2540:10;2145:10;2205:101;2442:\
    101;2585:101;1604:100;2078:101;1758:101;1563:101;1943:101;1797:100;1980:100;2873:10;2936:1\
    0;3046:;2679:10;2720:101;2808:10;2972:101;3047:;2496:001;2243:00;2480:00;2259:001;2352:00;\
    2623:00;2639:001;3048:;3049:;3050:;3051:;3052:;3053:;3054:;3055:;3056:;3057:;3058:;3059:;3\
    060:;3061:;3062:;3063:;3064:;3065:;3066:;3067:;3068:;3069:;3070:;3071:;3072:;1207:001;1420\
    :001;351:00;599:00;1191:00;1404:00;367:001;615:001;873:00;993:00;750:00;2396:0;2309:0;2545\
    :0;2150:0;2447:01;2210:01;2590:01;2240:100;2495:000;2477:100;2349:100;2620:100;2258:000;26\
    38:000;3073:;3074:;3075:;3076:;3077:;3078:;3079:;3080:;2083:01;1607:00;1763:01;1800:00;156\
    8:01;1948:01;1983:00;2938:0;2875:0;3047:0;2684:0;2974:01;2724:01;2811:0;3081:;3082:;3083:;\
    3084:;3085:;3086:;3087:;3088:;3089:;3090:;3091:;3092:;3093:;3094:;3095:;3096:;3097:;3098:;\
    1815:000;1816:001;2104:000;1623:001;1622:000;1998:000;1999:001;3099:;3100:;3101:;3102:;310\
    3:;3104:;3105:;3106:;2754:100;3014:000;3002:100;2909:100;3107:;2771:000;2845:100;3108:;310\
    9:;3110:;3111:;3112:;3113:;3114:;3115:;3116:;3117:;3015:001;2757:00;3003:00;2772:001;2910:\
    00;3108:00;3118:;2847:00;3119:;3120:;3121:;3122:;3123:;3124:;3125:;3126:;3127:;3128:;3129:\
    \x3b3130:;3131:;3132:;3133:;3134:;3135:;3136:;3137:;3138:;3139:;3140:;3141:;3142:;3143:;31\
    44:;3145:;3146:"
/-- The recorded number of reversed routes for row 064. -/
def RouteRow064Reversals : ℕ :=
    (certificateNumeral% "164779924659158303259300168710658748487757037110517017583551611561574\
    399")

/-- The route validity condition for a column of row 064. -/
abbrev RouteRow064Check (j : Fin 265) : Prop :=
  let route := (RouteRow064[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow064Reversals j.val == 1)
    (64, 0 + j.val) = true

theorem RouteRow064OK : ∀ j : Fin 265, RouteRow064Check j :=
  Scan338345.checkRow (w := 265) RouteRow064 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow064Reversals j == 1)
    (64, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 107. -/
def RouteRow107 : Array (Route 2) := doubleRoutes% "77:;90:00;87:10;116:101;82:01;240:;490:;29\
    0:1;538:1;709:;832:;952:;1087:;1302:;1130:1;1343:1;842:10;962:10;1097:10;1312:10;250:10;50\
    0:10;314:101;562:101;719:10;1154:101;1367:101;1507:;1704:;1891:;1517:10;1714:10;1901:10;20\
    50:;1133:0;1346:0;837:01;957:01;293:0;541:0;1092:01;1307:01;245:01;495:01;714:01;1744:1;15\
    47:1;1931:1;1550:0;2071:1;1747:0;1934:0;2158:;2196:1;2315:;2401:;2548:;2433:1;2576:1;2685:\
    \x3b2711:1;2812:;2876:;2939:;3048:;2965:1;3074:1;336:100;584:100;1177:000;1390:000;1176:10\
    0;1389:100;861:100;981:100;337:000;585:000;738:100;2325:10;2411:10;2558:10;2168:10;2213:10\
    1;2450:101;2593:101;1592:100;2086:101;1766:101;1571:101;1951:101;1785:100;1968:100;2886:10\
    \x3b2949:10;3058:10;2695:10;2727:101;2822:10;2977:101;3084:101;2451:001;2171:00;2414:00;22\
    14:001;2328:00;2561:00;2594:001;3147:;3148:;3149:;3150:;3151:;3152:;3153:;3154:;3155:;3156\
    :;3157:;3158:;3159:;3160:;3161:;3162:;3163:;3164:;3165:;3166:;3167:;3168:;3169:;3170:;3171\
    :;1155:001;1368:001;253:00;503:00;1100:00;1315:00;315:001;563:001;845:00;965:00;722:00;243\
    6:0;2320:01;2579:0;2199:0;2406:01;2163:01;2553:01;2228:100;2466:000;2465:100;2340:100;2608\
    :100;2229:000;2609:000;3172:;3173:;3174:;3175:;3176:;3177:;3178:;3179:;2055:01;1520:00;170\
    9:01;1717:00;1512:01;1896:01;1904:00;2968:0;2881:01;3077:0;2714:0;2944:01;2690:01;2817:01;\
    3053:01;3180:;3181:;3176:0;3182:;3183:;3184:;3185:;3186:;3187:;3188:;3189:;3190:;3191:;319\
    2:;3193:;3194:;3195:;1786:000;1767:001;2087:001;1572:001;1593:000;1969:000;1952:001;3196:;\
    3160:00;3197:;3198:;3199:;3200:;3201:;3202:;2742:100;2993:000;2992:100;2901:100;3099:100;2\
    743:000;2837:100;3100:000;3203:;3204:;3205:;3206:;3207:;3208:;3209:;3210:;3211:;2978:001;2\
    698:00;2952:00;2728:001;2889:00;3061:00;3085:001;2825:00;3212:;3213:;3214:;3215:;3216:;321\
    7:;3218:;3219:;3220:;3221:;3222:;3223:;3224:;3225:;3226:;3227:;3228:;3229:;3230:;3231:;323\
    2:;3233:;3234:;3235:;3236:;3237:;3238:;3239:"
/-- The recorded number of reversed routes for row 107. -/
def RouteRow107Reversals : ℕ :=
    (certificateNumeral% "219994843295529854885976119584966754708736258033181371966734029991968\
    767")

/-- The route validity condition for a column of row 107. -/
abbrev RouteRow107Check (j : Fin 265) : Prop :=
  let route := (RouteRow107[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow107Reversals j.val == 1)
    (107, 0 + j.val) = true

theorem RouteRow107OK : ∀ j : Fin 265, RouteRow107Check j :=
  Scan338345.checkRow (w := 265) RouteRow107 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow107Reversals j == 1)
    (107, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 108. -/
def RouteRow108 : Array (Route 2) := doubleRoutes% "78:;85:00;88:10;115:001;80:01;241:;491:;28\
    9:1;537:1;710:;833:;953:;1088:;1303:;1129:1;1342:1;843:10;963:10;1098:10;1313:10;251:10;50\
    1:10;317:101;565:101;720:10;1157:101;1370:101;1508:;1705:;1892:;1518:10;1715:10;1902:10;20\
    51:;1132:0;1345:0;835:01;955:01;292:0;540:0;1090:01;1305:01;243:01;493:01;712:01;1743:1;15\
    46:1;1930:1;1549:0;2070:1;1746:0;1933:0;2159:;2195:1;2316:;2402:;2549:;2432:1;2575:1;2686:\
    \x3b2710:1;2813:;2877:;2940:;3049:;2964:1;3073:1;341:100;589:100;1180:000;1393:000;1181:10\
    0;1394:100;864:000;984:000;340:000;588:000;741:000;2326:10;2412:10;2559:10;2169:10;2216:10\
    1;2453:101;2596:101;1597:100;2089:101;1769:101;1574:101;1954:101;1790:100;1973:100;2887:10\
    \x3b2950:10;3059:10;2696:10;2730:101;2823:10;2980:101;3087:101;2449:001;2166:00;2409:00;22\
    12:001;2323:00;2556:00;2592:001;3148:;3240:;3241:;3242:;3243:;3150:01;3244:;3245:;3246:;32\
    47:;3158:10;3248:;3249:;3199:000;3250:;3251:;3252:;3253:;3254:;3255:;3256:;3257:;3258:;325\
    9:;3260:;1153:001;1366:001;248:00;498:00;1095:00;1310:00;313:001;561:001;840:00;960:00;717\
    :00;2435:0;2318:01;2578:0;2198:0;2404:01;2161:01;2551:01;2233:100;2469:000;2470:100;2343:0\
    00;2613:100;2232:000;2612:000;3261:;3172:1;3262:;3263:;3184:101;3264:;3265:;3266:;2053:01;\
    1515:00;1707:01;1712:00;1510:01;1894:01;1899:00;2967:0;2879:01;3076:0;2713:0;2942:01;2688:\
    01;2815:01;3051:01;3267:;3268:;3175:0;3181:001;3269:;3263:0;3270:;3271:;3272:;3273:;3274:;\
    3275:;3276:;3277:;3278:;3279:;3280:;1789:000;1765:001;2085:001;1570:001;1596:000;1972:000;\
    1950:001;3200:100;3155:00;3281:;3282:;3246:00;3283:;3284:;3285:;2747:100;2996:000;2997:100\
    \x3b2904:000;3104:100;2746:000;2840:000;3103:000;3286:;3287:;3288:;3289:;3290:;3291:;3292:\
    \x3b3293:;3294:;2976:001;2693:00;2947:00;2726:001;2884:00;3056:00;3083:001;2820:00;3295:;3\
    296:;3297:;3298:;3299:;3300:;3301:;3302:;3303:;3304:;3305:;3306:;3307:;3308:;3309:;3310:;3\
    311:;3312:;3313:;3314:;3315:;3316:;3317:;3318:;3319:;3320:;3321:;3322:"
/-- The recorded number of reversed routes for row 108. -/
def RouteRow108Reversals : ℕ :=
    (certificateNumeral% "219994843732617064224246397546618774191715581615855940670717811541147\
    647")

/-- The route validity condition for a column of row 108. -/
abbrev RouteRow108Check (j : Fin 265) : Prop :=
  let route := (RouteRow108[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow108Reversals j.val == 1)
    (108, 0 + j.val) = true

theorem RouteRow108OK : ∀ j : Fin 265, RouteRow108Check j :=
  Scan338345.checkRow (w := 265) RouteRow108 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow108Reversals j == 1)
    (108, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 109. -/
def RouteRow109 : Array (Route 2) := doubleRoutes% "79:;92:00;89:10;118:101;83:01;242:;492:;29\
    1:1;539:1;711:;834:;954:;1089:;1304:;1131:1;1344:1;844:10;964:10;1099:10;1314:10;252:10;50\
    2:10;318:101;566:101;721:10;1158:101;1371:101;1509:;1706:;1893:;1519:10;1716:10;1903:10;20\
    52:;1134:0;1347:0;838:01;958:01;294:0;542:0;1093:01;1308:01;246:01;496:01;715:01;1745:1;15\
    48:1;1932:1;1551:0;2072:1;1748:0;1935:0;2160:;2197:1;2317:;2403:;2550:;2434:1;2577:1;2687:\
    \x3b2712:1;2814:;2878:;2941:;3050:;2966:1;3075:1;342:100;590:100;1183:000;1396:000;1182:10\
    0;1395:100;865:100;985:100;343:000;591:000;742:100;2327:10;2413:10;2560:10;2170:10;2217:10\
    1;2454:101;2597:101;1598:100;2090:101;1770:101;1575:101;1955:101;1791:100;1974:100;2888:10\
    \x3b2951:10;3060:10;2697:10;2731:101;2824:10;2981:101;3088:101;2455:001;2173:00;2416:00;22\
    18:001;2330:00;2563:00;2598:001;3149:;3241:;3323:;3244:01;3324:;3153:01;3325:;3326:;3285:0\
    00;3327:;3159:10;3249:10;3328:;3202:000;3329:;3330:;3331:;3332:;3333:;3334:;3335:;3336:;33\
    37:;3338:;3339:;1159:001;1372:001;255:00;505:00;1102:00;1317:00;319:001;567:001;847:00;967\
    :00;724:00;2437:0;2321:01;2580:0;2200:0;2407:01;2164:01;2554:01;2234:100;2472:000;2471:100\
    \x3b2344:100;2614:100;2235:000;2615:000;3262:1;3174:1;3340:;3270:101;3185:101;3341:;3342:;\
    3343:;2056:01;1522:00;1710:01;1719:00;1513:01;1897:01;1906:00;2969:0;2882:01;3078:0;2715:0\
    \x3b2945:01;2691:01;2818:01;3054:01;3344:;3271:001;3177:0;3186:001;3345:;3264:0;3341:0;334\
    6:;3347:;3348:;3349:;3350:;3351:;3352:;3353:;3354:;3355:;1792:000;1771:001;2091:001;1576:0\
    01;1599:000;1975:000;1956:001;3201:100;3162:00;3356:;3357:;3251:00;3284:100;3358:;3330:00;\
    2748:100;2999:000;2998:100;2905:100;3105:100;2749:000;2841:100;3106:000;3359:;3360:;3361:;\
    3362:;3363:;3364:;3365:;3366:;3367:;2982:001;2700:00;2954:00;2732:001;2891:00;3063:00;3089\
    :001;2827:00;3368:;3369:;3370:;3371:;3372:;3373:;3374:;3375:;3376:;3377:;3378:;3379:;3380:\
    \x3b3381:;3382:;3383:;3384:;3385:;3386:;3387:;3388:;3389:;3390:;3391:;3392:;3393:;3394:;33\
    95:"
/-- The recorded number of reversed routes for row 109. -/
def RouteRow109Reversals : ℕ :=
    (certificateNumeral% "219994847846378558671968844272048379877246581721338252297958162761252\
    863")

/-- The route validity condition for a column of row 109. -/
abbrev RouteRow109Check (j : Fin 265) : Prop :=
  let route := (RouteRow109[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow109Reversals j.val == 1)
    (109, 0 + j.val) = true

theorem RouteRow109OK : ∀ j : Fin 265, RouteRow109Check j :=
  Scan338345.checkRow (w := 265) RouteRow109 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow109Reversals j == 1)
    (109, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block343
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block343


open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

/-- The flag-action routes for row index 111. -/
def RouteRow111 : Array (Route 2) := doubleRoutes% "81:;86:00;86:10;114:001;81:01;244:;494:;29\
    5:1;543:1;713:;836:;956:;1091:;1306:;1135:1;1348:1;841:10;961:10;1096:10;1311:10;249:10;49\
    9:10;312:101;560:101;718:10;1152:101;1365:101;1511:;1708:;1895:;1516:10;1713:10;1900:10;20\
    54:;1135:0;1348:0;836:01;956:01;295:0;543:0;1091:01;1306:01;244:01;494:01;713:01;1749:1;15\
    52:1;1936:1;1552:0;2073:0;1749:0;1936:0;2162:;2201:1;2319:;2405:;2552:;2438:1;2581:1;2689:\
    \x3b2716:1;2816:;2880:;2943:;3052:;2970:1;3079:1;339:100;587:100;1179:000;1392:000;1179:10\
    0;1392:100;863:000;983:000;339:000;587:000;740:000;2324:10;2410:10;2557:10;2167:10;2211:10\
    1;2448:101;2591:101;1595:100;2084:101;1764:101;1569:101;1949:101;1788:100;1971:100;2885:10\
    \x3b2948:10;3057:10;2694:10;2725:101;2821:10;2975:101;3082:101;2448:001;2167:00;2410:00;22\
    11:001;2324:00;2557:00;2591:001;3151:;3243:;3324:;3243:01;3396:;3151:01;3324:01;3397:;3282\
    :000;3398:;3156:10;3247:10;3327:10;3198:000;3399:;3357:000;3400:;3401:;3402:;3403:;3404:;3\
    405:;3406:;3407:;3408:;1152:001;1365:001;249:00;499:00;1096:00;1311:00;312:001;560:001;841\
    :00;961:00;718:00;2438:0;2319:01;2581:0;2201:0;2405:01;2162:01;2552:01;2231:100;2468:000;2\
    468:100;2342:000;2611:100;2231:000;2611:000;3265:1;3178:1;3342:1;3267:101;3180:101;3344:10\
    1;3409:;3410:;2054:01;1516:00;1708:01;1713:00;1511:01;1895:01;1900:00;2970:0;2880:01;3079:\
    0;2716:0;2943:01;2689:01;2816:01;3052:01;3409:0;3267:001;3178:0;3180:001;3410:01;3265:0;33\
    42:0;3344:001;3411:;3412:;3413:;3412:01;3414:;3415:;3411:01;3413:01;3415:01;1788:000;1764:\
    001;2084:001;1569:001;1595:000;1971:000;1949:001;3198:100;3156:00;3399:01;3398:00;3247:00;\
    3282:100;3357:100;3327:00;2745:100;2995:000;2995:100;2903:000;3102:100;2745:000;2839:000;3\
    102:000;3416:;3417:;3418:;3419:;3420:;3421:;3422:;3423:;3424:;2975:001;2694:00;2948:00;272\
    5:001;2885:00;3057:00;3082:001;2821:00;3406:01;3403:01;3407:01;3401:01;3404:01;3400:01;340\
    2:01;3408:01;3405:01;3422:01;3419:01;3417:01;3420:01;3424:01;3416:01;3418:01;3423:01;3421:\
    01;3425:;3426:;3427:;3426:01;3428:;3429:;3425:01;3427:01;3430:;3429:01"
/-- The recorded number of reversed routes for row 111. -/
def RouteRow111Reversals : ℕ :=
    (certificateNumeral% "219994849697571383350256990153419433536723930655055948004429798370705\
    407")

/-- The route validity condition for a column of row 111. -/
abbrev RouteRow111Check (j : Fin 265) : Prop :=
  let route := (RouteRow111[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow111Reversals j.val == 1)
    (111, 0 + j.val) = true

theorem RouteRow111OK : ∀ j : Fin 265, RouteRow111Check j :=
  Scan338345.checkRow (w := 265) RouteRow111 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow111Reversals j == 1)
    (111, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 114. -/
def RouteRow114 : Array (Route 2) := doubleRoutes% "84:;91:00;91:10;117:001;84:01;247:;497:;29\
    6:1;544:1;716:;839:;959:;1094:;1309:;1136:1;1349:1;846:10;966:10;1101:10;1316:10;254:10;50\
    4:10;316:101;564:101;723:10;1156:101;1369:101;1514:;1711:;1898:;1521:10;1718:10;1905:10;20\
    57:;1136:0;1349:0;839:01;959:01;296:0;544:0;1094:01;1309:01;247:01;497:01;716:01;1750:1;15\
    53:1;1937:1;1553:0;2074:0;1750:0;1937:0;2165:;2202:1;2322:;2408:;2555:;2439:1;2582:1;2692:\
    \x3b2717:1;2819:;2883:;2946:;3055:;2971:1;3080:1;338:100;586:100;1178:000;1391:000;1178:10\
    0;1391:100;862:000;982:000;338:000;586:000;739:000;2329:10;2415:10;2562:10;2172:10;2215:10\
    1;2452:101;2595:101;1594:100;2088:101;1768:101;1573:101;1953:101;1787:100;1970:100;2890:10\
    \x3b2953:10;3062:10;2699:10;2729:101;2826:10;2979:101;3086:101;2452:001;2172:00;2415:00;22\
    15:001;2329:00;2562:00;2595:001;3154:;3245:;3326:;3245:01;3397:;3154:01;3326:01;3431:;3281\
    :000;3399:10;3161:10;3250:10;3329:10;3197:000;3432:;3356:000;3433:;3434:;3435:;3436:;3437:\
    \x3b3438:;3439:;3440:;3441:;1156:001;1369:001;254:00;504:00;1101:00;1316:00;316:001;564:00\
    1;846:00;966:00;723:00;2439:0;2322:01;2582:0;2202:0;2408:01;2165:01;2555:01;2230:100;2467:\
    000;2467:100;2341:000;2610:100;2230:000;2610:000;3266:1;3179:1;3343:1;3269:101;3183:101;33\
    45:101;3410:1;3442:;2057:01;1521:00;1711:01;1718:00;1514:01;1898:01;1905:00;2971:0;2883:01\
    \x3b3080:0;2717:0;2946:01;2692:01;2819:01;3055:01;3410:0;3269:001;3179:0;3183:001;3442:0;3\
    266:0;3343:0;3345:001;3443:;3444:;3445:;3444:01;3446:;3447:;3443:01;3445:01;3447:01;1787:0\
    00;1768:001;2088:001;1573:001;1594:000;1970:000;1953:001;3197:100;3161:00;3432:00;3399:00;\
    3250:00;3281:100;3356:100;3329:00;2744:100;2994:000;2994:100;2902:000;3101:100;2744:000;28\
    38:000;3101:000;3448:;3449:;3450:;3451:;3452:;3453:;3454:;3455:;3456:;2979:001;2699:00;295\
    3:00;2729:001;2890:00;3062:00;3086:001;2826:00;3439:01;3436:01;3440:01;3434:01;3437:01;343\
    3:01;3435:01;3441:01;3438:01;3454:01;3451:01;3449:01;3452:01;3456:01;3448:01;3450:01;3455:\
    01;3453:01;3457:;3458:;3459:;3458:01;3460:;3461:;3457:01;3459:01;3462:;3461:01"
/-- The recorded number of reversed routes for row 114. -/
def RouteRow114Reversals : ℕ :=
    (certificateNumeral% "219994849800415442702772713655425388489129299265910263641264931660103\
    679")

/-- The route validity condition for a column of row 114. -/
abbrev RouteRow114Check (j : Fin 265) : Prop :=
  let route := (RouteRow114[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow114Reversals j.val == 1)
    (114, 0 + j.val) = true

theorem RouteRow114OK : ∀ j : Fin 265, RouteRow114Check j :=
  Scan338345.checkRow (w := 265) RouteRow114 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow114Reversals j == 1)
    (114, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 123. -/
def RouteRow123 : Array (Route 2) := doubleRoutes% "93:;120:1;96:10;122:101;129:000;256:;506:;\
    321:1;569:1;725:;848:;968:;1103:;1318:;1161:1;1374:1;851:10;971:10;1106:10;1321:10;259:10;\
    509:10;323:101;571:101;728:10;1163:101;1376:101;1523:;1720:;1907:;1526:10;1723:10;1910:10;\
    2058:;1196:0;1409:0;878:0;998:0;356:0;604:0;1214:01;1427:01;374:01;622:01;755:0;1773:1;157\
    8:1;1958:1;1612:0;2093:1;1805:0;1988:0;2174:;2220:1;2331:;2417:;2564:;2457:1;2600:1;2701:;\
    2734:1;2828:;2892:;2955:;3064:;2984:1;3091:1;352:100;600:100;1210:000;1423:000;1192:100;14\
    05:100;874:100;994:100;370:000;618:000;751:100;2334:10;2420:10;2567:10;2177:10;2222:101;24\
    59:101;2602:101;1608:100;2095:101;1775:101;1580:101;1960:101;1801:100;1984:100;2895:10;295\
    8:10;3067:10;2704:10;2736:101;2831:10;2986:101;3093:101;2510:001;2275:00;2512:00;2273:001;\
    2364:001;2655:00;2653:001;3163:;3252:;3331:;3300:01;3400:;3217:01;3373:01;3433:;3296:000;3\
    403:10;3166:10;3255:10;3334:10;3213:000;3436:10;3369:000;3463:;3464:;3465:;3466:;3467:;346\
    8:;3469:;3470:;3471:;1221:001;1434:001;383:00;631:00;1223:00;1436:00;381:001;629:001;885:0\
    01;1005:001;762:001;2485:0;2357:0;2628:0;2248:0;2503:01;2266:01;2646:01;2244:100;2499:000;\
    2481:100;2353:100;2624:100;2262:000;2642:000;3273:1;3188:1;3348:1;3275:101;3190:101;3350:1\
    01;3412:1;3444:1;2111:01;1639:00;1823:01;1832:00;1630:01;2006:01;2015:00;3008:0;2915:0;311\
    3:0;2762:0;3021:01;2779:01;2852:0;3124:01;3420:0;3307:001;3207:0;3224:001;3452:0;3290:0;33\
    63:0;3380:001;3472:;3473:;3474:;3475:;3476:;3477:;3478:;3479:;3480:;1819:000;1830:001;2107\
    :000;1637:001;1626:000;2002:000;2013:001;3203:100;3226:00;3448:100;3416:100;3309:00;3286:1\
    00;3359:100;3382:00;2758:100;3017:000;3004:100;2911:100;3109:100;2775:000;2848:100;3120:00\
    0;3481:;3482:;3483:;3484:;3475:101;3485:;3486:;3487:;3488:;3028:001;2788:00;3030:00;2786:0\
    01;2922:001;3133:00;3131:001;2859:001;3489:;3490:;3491:;3492:;3493:;3494:;3495:;3496:;3497\
    :;3498:;3499:;3500:;3501:;3502:;3490:000;3503:;3504:;3505:;3506:;3507:;3508:;3509:;3510:;3\
    511:;3512:;3513:;3514:;3515:"
/-- The recorded number of reversed routes for row 123. -/
def RouteRow123Reversals : ℕ :=
    (certificateNumeral% "361872281047587818957993587228619383011993274017563925355411329688335\
    3911295")

/-- The route validity condition for a column of row 123. -/
abbrev RouteRow123Check (j : Fin 265) : Prop :=
  let route := (RouteRow123[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow123Reversals j.val == 1)
    (123, 0 + j.val) = true

theorem RouteRow123OK : ∀ j : Fin 265, RouteRow123Check j :=
  Scan338345.checkRow (w := 265) RouteRow123 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow123Reversals j == 1)
    (123, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 124. -/
def RouteRow124 : Array (Route 2) := doubleRoutes% "94:;119:1;97:10;125:101;131:01;257:;507:;3\
    20:1;568:1;726:;849:;969:;1104:;1319:;1160:1;1373:1;852:10;972:10;1107:10;1322:10;260:10;5\
    10:10;326:101;574:101;729:10;1166:101;1379:101;1524:;1721:;1908:;1527:10;1724:10;1911:10;2\
    059:;1195:0;1408:0;877:0;997:0;355:0;603:0;1212:01;1425:01;372:01;620:01;754:0;1772:1;1577\
    :1;1957:1;1611:0;2092:1;1804:0;1987:0;2175:;2219:1;2332:;2418:;2565:;2456:1;2599:1;2702:;2\
    733:1;2829:;2893:;2956:;3065:;2983:1;3090:1;358:100;606:100;1213:000;1426:000;1198:100;141\
    1:100;880:100;1000:100;373:000;621:000;757:100;2335:10;2421:10;2568:10;2178:10;2225:101;24\
    62:101;2605:101;1614:100;2098:101;1778:101;1583:101;1963:101;1807:100;1990:100;2896:10;295\
    9:10;3068:10;2705:10;2739:101;2832:10;2989:101;3096:101;2508:001;2270:00;2507:00;2271:001;\
    2362:00;2650:00;2651:001;3164:;3253:;3332:;3298:01;3401:;3215:01;3371:01;3434:;3299:000;34\
    04:10;3167:10;3256:10;3335:10;3216:000;3437:10;3372:000;3464:;3516:;3517:;3467:10;3518:;35\
    19:;3520:;3521:;3522:;1219:001;1432:001;378:00;626:00;1218:00;1431:00;379:001;627:001;883:\
    00;1003:00;760:00;2484:0;2356:0;2627:0;2247:0;2501:01;2264:01;2644:01;2250:100;2502:000;24\
    87:100;2359:100;2630:100;2265:000;2645:000;3272:1;3187:1;3347:1;3278:101;3193:101;3353:101\
    \x3b3411:1;3443:1;2109:01;1634:00;1821:01;1827:00;1628:01;2004:01;2010:00;3007:0;2914:0;31\
    12:0;2761:0;3019:01;2777:01;2851:0;3122:01;3419:0;3305:001;3206:0;3222:001;3451:0;3289:0;3\
    362:0;3378:001;3523:;3472:1;3524:;3484:0;3525:;3526:;3527:;3528:;3529:;1822:000;1828:001;2\
    110:000;1635:001;1629:000;2005:000;2011:001;3209:100;3221:00;3454:100;3422:100;3304:00;329\
    2:100;3365:100;3377:00;2764:100;3020:000;3010:100;2917:100;3115:100;2778:000;2854:100;3123\
    :000;3486:100;3530:;3531:;3527:101;3478:101;3532:;3533:;3534:;3535:;3026:001;2783:00;3025:\
    00;2784:001;2920:00;3128:00;3129:001;2857:00;3536:;3498:00;3537:;3538:;3539:;3492:01;3540:\
    \x3b3541:;3542:;3539:000;3543:;3544:;3499:001;3545:;3493:000;3546:;3547:;3548:;3549:;3550:\
    \x3b3551:;3552:;3553:;3554:;3555:;3556:;3557:;3558:"
/-- The recorded number of reversed routes for row 124. -/
def RouteRow124Reversals : ℕ :=
    (certificateNumeral% "464393583497850570101606771620914376287044533045991634459629357693438\
    3681535")

/-- The route validity condition for a column of row 124. -/
abbrev RouteRow124Check (j : Fin 265) : Prop :=
  let route := (RouteRow124[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow124Reversals j.val == 1)
    (124, 0 + j.val) = true

theorem RouteRow124OK : ∀ j : Fin 265, RouteRow124Check j :=
  Scan338345.checkRow (w := 265) RouteRow124 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow124Reversals j == 1)
    (124, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block343
end

section
namespace EN.Certificate.ReplayFlagActions.Block343


open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

/-- The flag-action routes for row index 125. -/
def RouteRow125 : Array (Route 2) := doubleRoutes% "95:;121:1;98:10;126:101;132:01;258:;508:;3\
    22:1;570:1;727:;850:;970:;1105:;1320:;1162:1;1375:1;853:10;973:10;1108:10;1323:10;261:10;5\
    11:10;327:101;575:101;730:10;1167:101;1380:101;1525:;1722:;1909:;1528:10;1725:10;1912:10;2\
    060:;1197:0;1410:0;879:0;999:0;357:0;605:0;1215:01;1428:01;375:01;623:01;756:0;1774:1;1579\
    :1;1959:1;1613:0;2094:1;1806:0;1989:0;2176:;2221:1;2333:;2419:;2566:;2458:1;2601:1;2703:;2\
    735:1;2830:;2894:;2957:;3066:;2985:1;3092:1;359:100;607:100;1217:000;1430:000;1199:100;141\
    2:100;881:100;1001:100;377:000;625:000;758:100;2336:10;2422:10;2569:10;2179:10;2226:101;24\
    63:101;2606:101;1615:100;2099:101;1779:101;1584:101;1964:101;1808:100;1991:100;2897:10;296\
    0:10;3069:10;2706:10;2740:101;2833:10;2990:101;3097:101;2515:001;2277:00;2514:00;2278:001;\
    2366:00;2657:00;2658:001;3165:;3254:;3333:;3301:01;3402:;3218:01;3374:01;3435:;3303:000;34\
    05:10;3168:10;3257:10;3336:10;3220:000;3438:10;3376:000;3465:;3517:;3559:;3468:10;3519:10;\
    3560:;3561:;3562:;3563:;1226:001;1439:001;385:00;633:00;1225:00;1438:00;386:001;634:001;88\
    7:00;1007:00;764:00;2486:0;2358:0;2629:0;2249:0;2504:01;2267:01;2647:01;2251:100;2506:000;\
    2488:100;2360:100;2631:100;2269:000;2649:000;3274:1;3189:1;3349:1;3279:101;3194:101;3354:1\
    01;3413:1;3445:1;2112:01;1641:00;1824:01;1834:00;1631:01;2007:01;2017:00;3009:0;2916:0;311\
    4:0;2763:0;3022:01;2780:01;2853:0;3125:01;3421:0;3312:001;3208:0;3229:001;3453:0;3291:0;33\
    64:0;3385:001;3524:1;3474:1;3564:;3485:0;3565:;3566:;3532:0;3567:;3568:;1826:000;1835:001;\
    2114:000;1642:001;1633:000;2009:000;2018:001;3210:100;3228:00;3455:100;3423:100;3311:00;32\
    93:100;3366:100;3384:00;2765:100;3024:000;3011:100;2918:100;3116:100;2782:000;2855:100;312\
    7:000;3487:100;3569:;3570:;3528:101;3479:101;3567:101;3534:100;3571:;3572:;3033:001;2790:0\
    0;3032:00;2791:001;2924:00;3135:00;3136:001;2861:00;3573:;3504:00;3574:;3540:01;3547:00;34\
    95:01;3575:;3576:;3577:;3542:000;3548:001;3578:;3505:001;3579:;3497:000;3580:;3577:000;358\
    1:;3582:;3583:;3584:;3585:;3586:;3587:;3588:;3589:;3590:;3591:"
/-- The recorded number of reversed routes for row 125. -/
def RouteRow125Reversals : ℕ :=
    (certificateNumeral% "193494041168886785045424173829029356954946812091527321693998240867300\
    29400063")

/-- The route validity condition for a column of row 125. -/
abbrev RouteRow125Check (j : Fin 265) : Prop :=
  let route := (RouteRow125[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow125Reversals j.val == 1)
    (125, 0 + j.val) = true

theorem RouteRow125OK : ∀ j : Fin 265, RouteRow125Check j :=
  Scan338345.checkRow (w := 265) RouteRow125 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow125Reversals j == 1)
    (125, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 129. -/
def RouteRow129 : Array (Route 2) := doubleRoutes% "99:;123:1;99:10;123:101;128:01;262:;512:;3\
    24:1;572:1;731:;854:;974:;1109:;1324:;1164:1;1377:1;854:10;974:10;1109:10;1324:10;262:10;5\
    12:10;324:101;572:101;731:10;1164:101;1377:101;1529:;1726:;1913:;1529:10;1726:10;1913:10;2\
    061:;1193:0;1406:0;875:0;995:0;353:0;601:0;1209:01;1422:01;369:01;617:01;752:0;1776:1;1581\
    :1;1961:1;1609:0;2096:1;1802:0;1985:0;2180:;2223:1;2337:;2423:;2570:;2460:1;2603:1;2707:;2\
    737:1;2834:;2898:;2961:;3070:;2987:1;3094:1;353:100;601:100;1209:000;1422:000;1193:100;140\
    6:100;875:100;995:100;369:000;617:000;752:100;2337:10;2423:10;2570:10;2180:10;2223:101;246\
    0:101;2603:101;1609:100;2096:101;1776:101;1581:101;1961:101;1802:100;1985:100;2898:10;2961\
    :10;3070:10;2707:10;2737:101;2834:10;2987:101;3094:101;2509:001;2272:00;2509:00;2272:001;2\
    363:00;2652:00;2652:001;3169:;3258:;3337:;3295:01;3406:;3212:01;3368:01;3439:;3295:000;340\
    6:10;3169:10;3258:10;3337:10;3212:000;3439:10;3368:000;3469:;3520:;3561:;3469:10;3520:10;3\
    561:10;3592:;3593:;3593:10;1220:001;1433:001;380:00;628:00;1220:00;1433:00;380:001;628:001\
    \x3b884:00;1004:00;761:00;2482:0;2354:0;2625:0;2245:0;2498:01;2261:01;2641:01;2245:100;249\
    8:000;2482:100;2354:100;2625:100;2261:000;2641:000;3276:1;3191:1;3351:1;3276:101;3191:101;\
    3351:101;3414:1;3446:1;2106:01;1636:00;1818:01;1829:00;1625:01;2001:01;2012:00;3005:0;2912\
    :0;3110:0;2759:0;3016:01;2774:01;2849:0;3119:01;3417:0;3306:001;3204:0;3223:001;3449:0;328\
    7:0;3360:0;3379:001;3525:1;3476:1;3565:1;3482:0;3594:;3595:;3530:0;3569:0;3596:;1818:000;1\
    829:001;2106:000;1636:001;1625:000;2001:000;2012:001;3204:100;3223:00;3449:100;3417:100;33\
    06:00;3287:100;3360:100;3379:00;2759:100;3016:000;3005:100;2912:100;3110:100;2774:000;2849\
    :100;3119:000;3482:100;3594:10;3595:10;3525:101;3476:101;3565:101;3530:100;3569:100;3596:1\
    0;3027:001;2785:00;3027:00;2785:001;2921:00;3130:00;3130:001;2858:00;3597:;3500:00;3598:;3\
    536:01;3544:00;3489:01;3573:01;3599:;3578:00;3536:000;3544:001;3597:10;3500:001;3598:10;34\
    89:000;3599:10;3573:000;3578:001;3600:;3601:;3602:;3600:10;3601:10;3602:10;3603:;3604:;360\
    4:10;3605:"
/-- The recorded number of reversed routes for row 129. -/
def RouteRow129Reversals : ℕ :=
    (certificateNumeral% "483681005244884361226097032093808663976304025247843570221543930357779\
    22564095")

/-- The route validity condition for a column of row 129. -/
abbrev RouteRow129Check (j : Fin 265) : Prop :=
  let route := (RouteRow129[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow129Reversals j.val == 1)
    (129, 0 + j.val) = true

theorem RouteRow129OK : ∀ j : Fin 265, RouteRow129Check j :=
  Scan338345.checkRow (w := 265) RouteRow129 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow129Reversals j == 1)
    (129, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 130. -/
def RouteRow130 : Array (Route 2) := doubleRoutes% "100:;124:1;101:10;127:101;130:01;263:;513:\
    \x3b325:1;573:1;732:;855:;975:;1110:;1325:;1165:1;1378:1;856:10;976:10;1111:10;1326:10;264\
    :10;514:10;328:101;576:101;733:10;1168:101;1381:101;1530:;1727:;1914:;1531:10;1728:10;1915\
    :10;2062:;1194:0;1407:0;876:0;996:0;354:0;602:0;1211:01;1424:01;371:01;619:01;753:0;1777:1\
    \x3b1582:1;1962:1;1610:0;2097:1;1803:0;1986:0;2181:;2224:1;2338:;2424:;2571:;2461:1;2604:1\
    \x3b2708:;2738:1;2835:;2899:;2962:;3071:;2988:1;3095:1;360:100;608:100;1216:000;1429:000;1\
    200:100;1413:100;882:100;1002:100;376:000;624:000;759:100;2339:10;2425:10;2572:10;2182:10;\
    2227:101;2464:101;2607:101;1616:100;2100:101;1780:101;1585:101;1965:101;1809:100;1992:100;\
    2900:10;2963:10;3072:10;2709:10;2741:101;2836:10;2991:101;3098:101;2513:001;2274:00;2511:0\
    0;2276:001;2365:00;2654:00;2656:001;3170:;3259:;3338:;3297:01;3407:;3214:01;3370:01;3440:;\
    3302:000;3408:10;3171:10;3260:10;3339:10;3219:000;3441:10;3375:000;3470:;3521:;3562:;3471:\
    10;3522:10;3563:10;3593:;3606:;3607:;1224:001;1437:001;382:00;630:00;1222:00;1435:00;384:0\
    01;632:001;886:00;1006:00;763:00;2483:0;2355:0;2626:0;2246:0;2500:01;2263:01;2643:01;2252:\
    100;2505:000;2489:100;2361:100;2632:100;2268:000;2648:000;3277:1;3192:1;3352:1;3280:101;31\
    95:101;3355:101;3415:1;3447:1;2108:01;1638:00;1820:01;1831:00;1627:01;2003:01;2014:00;3006\
    :0;2913:0;3111:0;2760:0;3018:01;2776:01;2850:0;3121:01;3418:0;3310:001;3205:0;3227:001;345\
    0:0;3288:0;3361:0;3383:001;3526:1;3477:1;3566:1;3483:0;3595:1;3608:;3531:0;3570:0;3609:;18\
    25:000;1833:001;2113:000;1640:001;1632:000;2008:000;2016:001;3211:100;3225:00;3456:100;342\
    4:100;3308:00;3294:100;3367:100;3381:00;2766:100;3023:000;3012:100;2919:100;3117:100;2781:\
    000;2856:100;3126:000;3488:100;3596:101;3609:101;3529:101;3480:101;3568:101;3535:100;3572:\
    100;3610:;3031:001;2787:00;3029:00;2789:001;2923:00;3132:00;3134:001;2860:00;3598:01;3502:\
    00;3611:;3537:01;3545:00;3491:01;3574:01;3612:;3579:00;3541:000;3546:001;3599:000;3503:001\
    \x3b3612:000;3496:000;3613:;3576:000;3580:001;3614:;3615:;3616:;3617:;3618:;3619:;3620:;36\
    21:;3622:;3623:"
/-- The recorded number of reversed routes for row 130. -/
def RouteRow130Reversals : ℕ :=
    (certificateNumeral% "506298856333978453689761135809062063848527760079357312424016335139490\
    62234111")

/-- The route validity condition for a column of row 130. -/
abbrev RouteRow130Check (j : Fin 265) : Prop :=
  let route := (RouteRow130[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow130Reversals j.val == 1)
    (130, 0 + j.val) = true

theorem RouteRow130OK : ∀ j : Fin 265, RouteRow130Check j :=
  Scan338345.checkRow (w := 265) RouteRow130 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow130Reversals j == 1)
    (130, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 255. -/
def RouteRow255 : Array (Route 2) := doubleRoutes% "133:;134:1;136:10;136:101;134:000;387:;635\
    :;388:1;636:1;765:;888:;1008:;1227:;1440:;1228:1;1441:1;890:10;1010:10;1230:10;1443:10;390\
    :10;638:10;390:101;638:101;767:10;1230:101;1443:101;1643:;1836:;2019:;1646:10;1839:10;2022\
    :10;2115:;1231:0;1444:0;891:0;1011:0;391:0;639:0;1233:01;1446:01;393:01;641:01;768:0;1837:\
    1;1644:1;2020:1;1647:0;2116:1;1840:0;2023:0;2279:;2280:1;2367:;2516:;2659:;2517:1;2660:1;2\
    792:;2793:1;2862:;2925:;3034:;3137:;3035:1;3138:1;387:100;635:100;1228:000;1441:000;1227:1\
    00;1440:100;888:100;1008:100;388:000;636:000;765:100;2369:10;2519:10;2662:10;2282:10;2282:\
    101;2519:101;2662:101;1643:100;2115:100;1839:101;1646:101;2022:101;1836:100;2019:100;2927:\
    10;3037:10;3140:10;2795:10;2795:101;2864:10;3037:101;3140:101;2520:001;2285:00;2522:00;228\
    3:001;2370:001;2665:00;2663:001;3230:;3313:;3386:;3319:01;3425:;3236:01;3392:01;3457:;3314\
    :000;3426:000;3233:10;3316:10;3389:10;3231:000;3458:000;3387:000;3506:;3549:;3582:;3509:10\
    \x3b3552:10;3585:10;3600:;3614:;3617:10;1231:001;1444:001;393:00;641:00;1233:00;1446:00;39\
    1:001;639:001;891:001;1011:001;768:001;2520:0;2370:0;2663:0;2283:0;2522:01;2285:01;2665:01\
    \x3b2279:100;2517:000;2516:100;2367:100;2659:100;2280:000;2660:000;3314:1;3231:1;3387:1;33\
    16:101;3233:101;3389:101;3426:1;3458:1;2118:00;1649:00;1842:01;1842:00;1649:01;2025:01;202\
    5:00;3038:0;2928:0;3141:0;2796:0;3040:01;2798:01;2865:0;3143:01;3428:0;3317:001;3234:0;323\
    4:001;3460:0;3317:0;3390:0;3390:001;3550:1;3507:1;3583:1;3510:0;3601:1;3615:1;3553:0;3586:\
    0;3618:0;1837:000;1840:001;2116:000;1647:001;1644:000;2020:000;2023:001;3230:100;3236:00;3\
    457:100;3425:100;3319:00;3313:100;3386:100;3392:00;2792:100;3035:000;3034:100;2925:100;313\
    7:100;2793:000;2862:100;3138:000;3506:100;3600:100;3617:101;3552:101;3509:101;3585:101;354\
    9:100;3582:100;3614:100;3038:001;2798:00;3040:00;2796:001;2928:001;3143:00;3141:001;2865:0\
    01;3603:00;3512:00;3620:01;3555:01;3555:00;3512:01;3588:01;3620:00;3588:00;3550:000;3553:0\
    01;3601:000;3510:001;3615:000;3507:000;3618:001;3583:000;3586:001;3624:;3625:;3626:;3627:;\
    3627:100;3628:;3625:000;3629:;3626:100;3629:100"
/-- The recorded number of reversed routes for row 255. -/
def RouteRow255Reversals : ℕ :=
    (certificateNumeral% "376324290021277635126605701278235700523127450163331833128237148025717\
    6713297919")

/-- The route validity condition for a column of row 255. -/
abbrev RouteRow255Check (j : Fin 265) : Prop :=
  let route := (RouteRow255[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow255Reversals j.val == 1)
    (255, 0 + j.val) = true

theorem RouteRow255OK : ∀ j : Fin 265, RouteRow255Check j :=
  Scan338345.checkRow (w := 265) RouteRow255 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow255Reversals j == 1)
    (255, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block343
end

section
namespace EN.Certificate.ReplayFlagActions.Block343


open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

/-- The flag-action routes for row index 257. -/
def RouteRow257 : Array (Route 2) := doubleRoutes% "135:;135:1;137:0;138:101;138:01;389:;637:;\
    389:1;637:1;766:;889:;1009:;1229:;1442:;1229:1;1442:1;892:10;1012:10;1232:10;1445:10;392:1\
    0;640:10;394:101;642:101;769:10;1234:101;1447:101;1645:;1838:;2021:;1648:10;1841:10;2024:1\
    0;2117:;1232:0;1445:0;892:0;1012:0;392:0;640:0;1234:01;1447:01;394:01;642:01;769:0;1838:1;\
    1645:1;2021:1;1648:0;2117:1;1841:0;2024:0;2281:;2281:1;2368:;2518:;2661:;2518:1;2661:1;279\
    4:;2794:1;2863:;2926:;3036:;3139:;3036:1;3139:1;395:100;643:100;1236:000;1449:000;1235:100\
    \x3b1448:100;893:100;1013:100;396:000;644:000;770:100;2371:10;2521:10;2664:10;2284:10;2286\
    :101;2523:101;2666:101;1651:100;2119:101;1843:101;1650:101;2026:101;1844:100;2027:100;2929\
    :10;3039:10;3142:10;2797:10;2799:101;2866:10;3041:101;3144:101;2525:001;2287:00;2524:00;22\
    88:001;2372:00;2667:00;2668:001;3232:;3315:;3388:;3320:01;3427:;3237:01;3393:01;3459:;3322\
    :000;3429:10;3235:10;3318:10;3391:10;3239:000;3461:10;3395:000;3508:;3551:;3584:;3511:10;3\
    554:10;3587:10;3602:;3616:;3619:10;1236:001;1449:001;395:00;643:00;1235:00;1448:00;396:001\
    \x3b644:001;893:00;1013:00;770:00;2521:0;2371:0;2664:0;2284:0;2523:01;2286:01;2666:01;2287\
    :100;2525:000;2524:100;2372:100;2667:100;2288:000;2668:000;3315:1;3232:1;3388:1;3320:101;3\
    237:101;3393:101;3427:1;3459:1;2119:01;1651:00;1843:01;1844:00;1650:01;2026:01;2027:00;303\
    9:0;2929:0;3142:0;2797:0;3041:01;2799:01;2866:0;3144:01;3429:0;3322:001;3235:0;3239:001;34\
    61:0;3318:0;3391:0;3395:001;3551:1;3508:1;3584:1;3511:0;3602:1;3616:1;3554:0;3587:0;3619:0\
    \x3b1845:000;1845:001;2120:000;1652:001;1652:000;2028:000;2028:001;3238:100;3238:00;3462:0\
    0;3430:00;3321:00;3321:100;3394:100;3394:00;2800:100;3043:000;3042:100;2930:100;3145:100;2\
    801:000;2867:100;3146:000;3514:100;3604:101;3621:101;3556:101;3513:101;3589:101;3557:100;3\
    590:100;3622:100;3043:001;2800:00;3042:00;2801:001;2930:00;3145:00;3146:001;2867:00;3604:0\
    1;3514:00;3621:01;3556:01;3557:00;3513:01;3589:01;3622:00;3590:00;3558:000;3558:001;3605:0\
    00;3515:001;3623:000;3515:000;3623:001;3591:000;3591:001;3626:;3626:1;3630:;3628:0;3629:10\
    1;3631:;3629:01;3631:0;3632:;3632:1"
/-- The recorded number of reversed routes for row 257. -/
def RouteRow257Reversals : ℕ :=
    (certificateNumeral% "127371298161047814965928083509556698638596983132204620443403342408704\
    44260392959")

/-- The route validity condition for a column of row 257. -/
abbrev RouteRow257Check (j : Fin 265) : Prop :=
  let route := (RouteRow257[j.val]?).getD default
  numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow257Reversals j.val == 1)
    (257, 0 + j.val) = true

theorem RouteRow257OK : ∀ j : Fin 265, RouteRow257Check j :=
  Scan338345.checkRow (w := 265) RouteRow257 (fun j route =>
    numericPackedEitherRouteOK 265 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow257Reversals j == 1)
    (257, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block343
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block343 -/
section
/- EN.Certificate.ReplayFlagActions.Block343.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block343



open EN.Certificate.ReplayGluingRows.Block343 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 265) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 265) :
    let route := (RouteRow000[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 0, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow000OK j
  unfold RouteRow000Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow000[j.val]?.getD default)
    (packedImage 1 RouteRow000Reversals j.val == 1)
    (blockIndex 0, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 0 (by decide)] using hk)
theorem RouteRow005Valid (j : Fin 265) :
    let route := (RouteRow005[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 5, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow005OK j
  unfold RouteRow005Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow005[j.val]?.getD default)
    (packedImage 1 RouteRow005Reversals j.val == 1)
    (blockIndex 5, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 5 (by decide)] using hk)
theorem RouteRow006Valid (j : Fin 265) :
    let route := (RouteRow006[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 6, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow006OK j
  unfold RouteRow006Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow006[j.val]?.getD default)
    (packedImage 1 RouteRow006Reversals j.val == 1)
    (blockIndex 6, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 6 (by decide)] using hk)
theorem RouteRow009Valid (j : Fin 265) :
    let route := (RouteRow009[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 9, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow009OK j
  unfold RouteRow009Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow009[j.val]?.getD default)
    (packedImage 1 RouteRow009Reversals j.val == 1)
    (blockIndex 9, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 9 (by decide)] using hk)
theorem RouteRow010Valid (j : Fin 265) :
    let route := (RouteRow010[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 10, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow010OK j
  unfold RouteRow010Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow010[j.val]?.getD default)
    (packedImage 1 RouteRow010Reversals j.val == 1)
    (blockIndex 10, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 10 (by decide)] using hk)
theorem RouteRow011Valid (j : Fin 265) :
    let route := (RouteRow011[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 11, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow011OK j
  unfold RouteRow011Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow011[j.val]?.getD default)
    (packedImage 1 RouteRow011Reversals j.val == 1)
    (blockIndex 11, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 11 (by decide)] using hk)
theorem RouteRow012Valid (j : Fin 265) :
    let route := (RouteRow012[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 12, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow012OK j
  unfold RouteRow012Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow012[j.val]?.getD default)
    (packedImage 1 RouteRow012Reversals j.val == 1)
    (blockIndex 12, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 12 (by decide)] using hk)
theorem RouteRow013Valid (j : Fin 265) :
    let route := (RouteRow013[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 13, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow013OK j
  unfold RouteRow013Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow013[j.val]?.getD default)
    (packedImage 1 RouteRow013Reversals j.val == 1)
    (blockIndex 13, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 13 (by decide)] using hk)
theorem RouteRow027Valid (j : Fin 265) :
    let route := (RouteRow027[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 27, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow027OK j
  unfold RouteRow027Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow027[j.val]?.getD default)
    (packedImage 1 RouteRow027Reversals j.val == 1)
    (blockIndex 27, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 27 (by decide)] using hk)
theorem RouteRow028Valid (j : Fin 265) :
    let route := (RouteRow028[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 28, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow028OK j
  unfold RouteRow028Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow028[j.val]?.getD default)
    (packedImage 1 RouteRow028Reversals j.val == 1)
    (blockIndex 28, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 28 (by decide)] using hk)
theorem RouteRow029Valid (j : Fin 265) :
    let route := (RouteRow029[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 29, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow029OK j
  unfold RouteRow029Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow029[j.val]?.getD default)
    (packedImage 1 RouteRow029Reversals j.val == 1)
    (blockIndex 29, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 29 (by decide)] using hk)
theorem RouteRow033Valid (j : Fin 265) :
    let route := (RouteRow033[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 33, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow033OK j
  unfold RouteRow033Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow033[j.val]?.getD default)
    (packedImage 1 RouteRow033Reversals j.val == 1)
    (blockIndex 33, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 33 (by decide)] using hk)
theorem RouteRow052Valid (j : Fin 265) :
    let route := (RouteRow052[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 52, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow052OK j
  unfold RouteRow052Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow052[j.val]?.getD default)
    (packedImage 1 RouteRow052Reversals j.val == 1)
    (blockIndex 52, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 52 (by decide)] using hk)
theorem RouteRow054Valid (j : Fin 265) :
    let route := (RouteRow054[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 54, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow054OK j
  unfold RouteRow054Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow054[j.val]?.getD default)
    (packedImage 1 RouteRow054Reversals j.val == 1)
    (blockIndex 54, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 54 (by decide)] using hk)
theorem RouteRow055Valid (j : Fin 265) :
    let route := (RouteRow055[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 55, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow055OK j
  unfold RouteRow055Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow055[j.val]?.getD default)
    (packedImage 1 RouteRow055Reversals j.val == 1)
    (blockIndex 55, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 55 (by decide)] using hk)
theorem RouteRow056Valid (j : Fin 265) :
    let route := (RouteRow056[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 56, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow056OK j
  unfold RouteRow056Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow056[j.val]?.getD default)
    (packedImage 1 RouteRow056Reversals j.val == 1)
    (blockIndex 56, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 56 (by decide)] using hk)
theorem RouteRow059Valid (j : Fin 265) :
    let route := (RouteRow059[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 59, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow059OK j
  unfold RouteRow059Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow059[j.val]?.getD default)
    (packedImage 1 RouteRow059Reversals j.val == 1)
    (blockIndex 59, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 59 (by decide)] using hk)
theorem RouteRow061Valid (j : Fin 265) :
    let route := (RouteRow061[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 61, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow061OK j
  unfold RouteRow061Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow061[j.val]?.getD default)
    (packedImage 1 RouteRow061Reversals j.val == 1)
    (blockIndex 61, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 61 (by decide)] using hk)
theorem RouteRow062Valid (j : Fin 265) :
    let route := (RouteRow062[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 62, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow062OK j
  unfold RouteRow062Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow062[j.val]?.getD default)
    (packedImage 1 RouteRow062Reversals j.val == 1)
    (blockIndex 62, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 62 (by decide)] using hk)
theorem RouteRow063Valid (j : Fin 265) :
    let route := (RouteRow063[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 63, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow063OK j
  unfold RouteRow063Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow063[j.val]?.getD default)
    (packedImage 1 RouteRow063Reversals j.val == 1)
    (blockIndex 63, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 63 (by decide)] using hk)
theorem RouteRow064Valid (j : Fin 265) :
    let route := (RouteRow064[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 64, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow064OK j
  unfold RouteRow064Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow064[j.val]?.getD default)
    (packedImage 1 RouteRow064Reversals j.val == 1)
    (blockIndex 64, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 64 (by decide)] using hk)
theorem RouteRow107Valid (j : Fin 265) :
    let route := (RouteRow107[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 107, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow107OK j
  unfold RouteRow107Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow107[j.val]?.getD default)
    (packedImage 1 RouteRow107Reversals j.val == 1)
    (blockIndex 107, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 107 (by decide)] using hk)
theorem RouteRow108Valid (j : Fin 265) :
    let route := (RouteRow108[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 108, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow108OK j
  unfold RouteRow108Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow108[j.val]?.getD default)
    (packedImage 1 RouteRow108Reversals j.val == 1)
    (blockIndex 108, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 108 (by decide)] using hk)
theorem RouteRow109Valid (j : Fin 265) :
    let route := (RouteRow109[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 109, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow109OK j
  unfold RouteRow109Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow109[j.val]?.getD default)
    (packedImage 1 RouteRow109Reversals j.val == 1)
    (blockIndex 109, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 109 (by decide)] using hk)
theorem RouteRow111Valid (j : Fin 265) :
    let route := (RouteRow111[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 111, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow111OK j
  unfold RouteRow111Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow111[j.val]?.getD default)
    (packedImage 1 RouteRow111Reversals j.val == 1)
    (blockIndex 111, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 111 (by decide)] using hk)
theorem RouteRow114Valid (j : Fin 265) :
    let route := (RouteRow114[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 114, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow114OK j
  unfold RouteRow114Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow114[j.val]?.getD default)
    (packedImage 1 RouteRow114Reversals j.val == 1)
    (blockIndex 114, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 114 (by decide)] using hk)
theorem RouteRow123Valid (j : Fin 265) :
    let route := (RouteRow123[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 123, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow123OK j
  unfold RouteRow123Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow123[j.val]?.getD default)
    (packedImage 1 RouteRow123Reversals j.val == 1)
    (blockIndex 123, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 123 (by decide)] using hk)
theorem RouteRow124Valid (j : Fin 265) :
    let route := (RouteRow124[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 124, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow124OK j
  unfold RouteRow124Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow124[j.val]?.getD default)
    (packedImage 1 RouteRow124Reversals j.val == 1)
    (blockIndex 124, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 124 (by decide)] using hk)
theorem RouteRow125Valid (j : Fin 265) :
    let route := (RouteRow125[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 125, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow125OK j
  unfold RouteRow125Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow125[j.val]?.getD default)
    (packedImage 1 RouteRow125Reversals j.val == 1)
    (blockIndex 125, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 125 (by decide)] using hk)
theorem RouteRow129Valid (j : Fin 265) :
    let route := (RouteRow129[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 129, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow129OK j
  unfold RouteRow129Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow129[j.val]?.getD default)
    (packedImage 1 RouteRow129Reversals j.val == 1)
    (blockIndex 129, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 129 (by decide)] using hk)
theorem RouteRow130Valid (j : Fin 265) :
    let route := (RouteRow130[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 130, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow130OK j
  unfold RouteRow130Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow130[j.val]?.getD default)
    (packedImage 1 RouteRow130Reversals j.val == 1)
    (blockIndex 130, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 130 (by decide)] using hk)
theorem RouteRow255Valid (j : Fin 265) :
    let route := (RouteRow255[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 255, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow255OK j
  unfold RouteRow255Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow255[j.val]?.getD default)
    (packedImage 1 RouteRow255Reversals j.val == 1)
    (blockIndex 255, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 255 (by decide)] using hk)
theorem RouteRow257Valid (j : Fin 265) :
    let route := (RouteRow257[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 257, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow257OK j
  unfold RouteRow257Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow257[j.val]?.getD default)
    (packedImage 1 RouteRow257Reversals j.val == 1)
    (blockIndex 257, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 257 (by decide)] using hk)

/-- The base positions and action digits for all row routes. -/
def firstRoutes : Array (Fin 33 × List (Fin 2)) := #[(0, []), (0, [1]), (0, [0]), (0, [0, 0, 1
    ]), (0, [0, 1]), (1, []), (2, []), (1, [1]), (2, [1]), (3, []), (4, []), (5, []), (6, []),
    (7, []), (6, [1]), (7, [1]), (4, [1, 0]), (5, [1, 0]), (6, [1, 0]), (7, [1, 0]), (1, [1, 0
    ]), (2, [1, 0]), (1, [1, 0, 1]), (2, [1, 0, 1]), (3, [1, 0]), (6, [1, 0, 1]), (7, [1, 0, 1
    ]), (8, []), (9, []), (10, []), (8, [1, 0]), (9, [1, 0]), (10, [1, 0]), (11, []), (6, [0]),
    (7, [0]), (4, [0]), (5, [0]), (1, [0]), (2, [0]), (6, [0, 1]), (7, [0, 1]), (1, [0, 1]), (2,
    [0, 1]), (3, [0]), (9, [1]), (8, [1]), (10, [1]), (8, [0]), (11, [0]), (9, [0]), (10, [0]),
    (12, []), (12, [1]), (13, []), (14, []), (15, []), (14, [1]), (15, [1]), (16, []), (16, [1
    ]), (17, []), (18, []), (19, []), (20, []), (19, [1]), (20, [1]), (1, [1, 0, 0]), (2, [1, 0,
    0]), (6, [0, 0, 0]), (7, [0, 0, 0]), (6, [1, 0, 0]), (7, [1, 0, 0]), (4, [0, 0, 0]), (5, [0,
    0, 0]), (1, [0, 0, 0]), (2, [0, 0, 0]), (3, [0, 0, 0]), (13, [1, 0]), (14, [1, 0]), (15, [1,
    0]), (12, [1, 0]), (12, [1, 0, 1]), (14, [1, 0, 1]), (15, [1, 0, 1]), (8, [1, 0, 0]), (11, [
    1, 0, 0]), (9, [1, 0, 1]), (8, [1, 0, 1]), (10, [1, 0, 1]), (9, [1, 0, 0]), (10, [1, 0, 0]),
    (18, [1, 0]), (19, [1, 0]), (20, [1, 0]), (16, [1, 0]), (16, [1, 0, 1]), (17, [1, 0]), (19,
    [1, 0, 1]), (20, [1, 0, 1]), (14, [0, 0, 1]), (12, [0, 0]), (14, [0, 0]), (12, [0, 0, 1]),
    (13, [0, 0]), (15, [0, 0]), (15, [0, 0, 1]), (21, []), (22, []), (23, []), (22, [0, 1]),
    (24, []), (21, [0, 1]), (23, [0, 1]), (25, []), (22, [0, 0, 0]), (24, [1, 0]), (21, [1, 0]),
    (22, [1, 0]), (23, [1, 0]), (21, [0, 0, 0]), (25, [1, 0]), (23, [0, 0, 0]), (26, []), (27, [
    ]), (28, []), (26, [1, 0]), (27, [1, 0]), (28, [1, 0]), (29, []), (30, []), (30, [1, 0]),
    (6, [0, 0, 1]), (7, [0, 0, 1]), (1, [0, 0]), (2, [0, 0]), (6, [0, 0]), (7, [0, 0]), (1, [0,
    0, 1]), (2, [0, 0, 1]), (4, [0, 0]), (5, [0, 0]), (3, [0, 0]), (14, [0]), (13, [0]), (15, [0
    ]), (12, [0]), (14, [0, 1]), (12, [0, 1]), (15, [0, 1]), (12, [1, 0, 0]), (14, [0, 0, 0]),
    (14, [1, 0, 0]), (13, [0, 0, 0]), (15, [1, 0, 0]), (12, [0, 0, 0]), (15, [0, 0, 0]), (22, [1
    ]), (21, [1]), (23, [1]), (22, [1, 0, 1]), (21, [1, 0, 1]), (23, [1, 0, 1]), (24, [1]), (25,
    [1]), (11, [0, 0]), (8, [0, 0]), (9, [0, 1]), (9, [0, 0]), (8, [0, 1]), (10, [0, 1]), (10, [
    0, 0]), (19, [0]), (18, [0]), (20, [0]), (16, [0]), (19, [0, 1]), (16, [0, 1]), (17, [0]),
    (20, [0, 1]), (24, [0]), (22, [0, 0, 1]), (21, [0]), (21, [0, 0, 1]), (25, [0]), (22, [0]),
    (23, [0]), (23, [0, 0, 1]), (27, [1]), (26, [1]), (28, [1]), (26, [0]), (29, [0]), (30, [1
    ]), (27, [0]), (28, [0]), (30, [0]), (9, [0, 0, 0]), (9, [0, 0, 1]), (11, [0, 0, 0]), (8, [
    0, 0, 1]), (8, [0, 0, 0]), (10, [0, 0, 0]), (10, [0, 0, 1]), (21, [1, 0, 0]), (21, [0, 0]),
    (25, [0, 0]), (24, [0, 0]), (22, [0, 0]), (22, [1, 0, 0]), (23, [1, 0, 0]), (23, [0, 0]),
    (16, [1, 0, 0]), (19, [0, 0, 0]), (19, [1, 0, 0]), (18, [0, 0, 0]), (20, [1, 0, 0]), (16, [
    0, 0, 0]), (17, [0, 0, 0]), (20, [0, 0, 0]), (26, [1, 0, 0]), (29, [1, 0, 0]), (30, [1, 0, 1
    ]), (27, [1, 0, 1]), (26, [1, 0, 1]), (28, [1, 0, 1]), (27, [1, 0, 0]), (28, [1, 0, 0]),
    (30, [1, 0, 0]), (19, [0, 0, 1]), (16, [0, 0]), (19, [0, 0]), (16, [0, 0, 1]), (18, [0, 0]),
    (20, [0, 0]), (20, [0, 0, 1]), (17, [0, 0]), (29, [0, 0]), (26, [0, 0]), (30, [0, 1]), (27,
    [0, 1]), (27, [0, 0]), (26, [0, 1]), (28, [0, 1]), (30, [0, 0]), (28, [0, 0]), (27, [0, 0, 0
    ]), (27, [0, 0, 1]), (29, [0, 0, 0]), (26, [0, 0, 1]), (30, [0, 0, 0]), (26, [0, 0, 0]),
    (30, [0, 0, 1]), (28, [0, 0, 0]), (28, [0, 0, 1]), (31, []), (31, [1]), (32, []), (31, [0]),
    (31, [0, 0, 1]), (32, [1, 0]), (31, [0, 1]), (32, [0]), (32, [0, 0, 0]), (32, [0, 0])]

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 265) : Fin 33 × List (Fin 2) :=
  firstRoutes[i.val]!

local notation "baseIndex" => Fin.ofNat _

/-- The base flag positions from which row routes begin. -/
def bases : Fin 33 → Fin 265 := ![baseIndex 0, baseIndex 5, baseIndex 6, baseIndex 9,
    baseIndex 10, baseIndex 11, baseIndex 12, baseIndex 13, baseIndex 27, baseIndex 28,
    baseIndex 29, baseIndex 33, baseIndex 52, baseIndex 54, baseIndex 55, baseIndex 56,
    baseIndex 59, baseIndex 61, baseIndex 62, baseIndex 63, baseIndex 64, baseIndex 107,
    baseIndex 108, baseIndex 109, baseIndex 111, baseIndex 114, baseIndex 123, baseIndex
    124, baseIndex 125, baseIndex 129, baseIndex 130, baseIndex 255, baseIndex 257]

/-- The validity condition for the first step of the route at this flag. -/
abbrev firstOK (i : Fin 265) : Prop :=
  (sizedRun flagsSize actions (firstRoute i).2 i i).1.val = (bases (firstRoute i).1).val

theorem firstPart0 : ∀ i : Fin (indexSliceWidth 265 (0 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (0 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart1 : ∀ i : Fin (indexSliceWidth 265 (1 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (1 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart2 : ∀ i : Fin (indexSliceWidth 265 (2 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (2 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart3 : ∀ i : Fin (indexSliceWidth 265 (3 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (3 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart4 : ∀ i : Fin (indexSliceWidth 265 (4 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (4 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart5 : ∀ i : Fin (indexSliceWidth 265 (5 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (5 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart6 : ∀ i : Fin (indexSliceWidth 265 (6 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (6 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart7 : ∀ i : Fin (indexSliceWidth 265 (7 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (7 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart8 : ∀ i : Fin (indexSliceWidth 265 (8 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (8 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart9 : ∀ i : Fin (indexSliceWidth 265 (9 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (9 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart10 : ∀ i : Fin (indexSliceWidth 265 (10 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (10 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart11 : ∀ i : Fin (indexSliceWidth 265 (11 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (11 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart12 : ∀ i : Fin (indexSliceWidth 265 (12 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (12 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart13 : ∀ i : Fin (indexSliceWidth 265 (13 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (13 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart14 : ∀ i : Fin (indexSliceWidth 265 (14 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (14 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart15 : ∀ i : Fin (indexSliceWidth 265 (15 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (15 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart16 : ∀ i : Fin (indexSliceWidth 265 (16 : Fin ((265 + 15) / 16))),
    firstOK (indexFromSlice (16 : Fin ((265 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel

theorem firstAll : ∀ i : Fin 265, firstOK i := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact firstPart0
  · exact firstPart1
  · exact firstPart2
  · exact firstPart3
  · exact firstPart4
  · exact firstPart5
  · exact firstPart6
  · exact firstPart7
  · exact firstPart8
  · exact firstPart9
  · exact firstPart10
  · exact firstPart11
  · exact firstPart12
  · exact firstPart13
  · exact firstPart14
  · exact firstPart15
  · exact firstPart16

/-- The cell routes for the selected base flag positions. -/
def routeRows : Fin 33 → Array (Route 2) := ![RouteRow000, RouteRow005, RouteRow006,
    RouteRow009, RouteRow010, RouteRow011, RouteRow012, RouteRow013, RouteRow027, RouteRow028,
    RouteRow029, RouteRow033, RouteRow052, RouteRow054, RouteRow055, RouteRow056, RouteRow059,
    RouteRow061, RouteRow062, RouteRow063, RouteRow064, RouteRow107, RouteRow108, RouteRow109,
    RouteRow111, RouteRow114, RouteRow123, RouteRow124, RouteRow125, RouteRow129, RouteRow130,
    RouteRow255, RouteRow257]

/-- The output serialization keys for a flag-pair cell on a base row. -/
def rowKeys (a : Fin 33) (j : Fin 265) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative
    ((routeRows a)[j.val]?.getD default)).keys

private theorem rowAt (a : Fin 33) (j : Fin 265)
    (index : ℕ) (row : Array (Route 2))
    (valid : gluingEither (present := flagsPresent) (blockIndex index, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (row[j.val]?.getD default)).keys)
    (hb : (bases a).cast flagsSize.symm = blockIndex index) (hr : routeRows a = row) :
    gluingEither (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm)
      (rowKeys a j) := by
  unfold rowKeys
  rw [hb, hr]
  exact valid

theorem rowKeys_eq (a : Fin 33) (j : Fin 265) :
    gluingEither (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm)
      (rowKeys a j) := by
  fin_cases a
  · exact rowAt _ _ 0 _ (RouteRow000Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 5 _ (RouteRow005Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 6 _ (RouteRow006Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 9 _ (RouteRow009Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 10 _ (RouteRow010Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 11 _ (RouteRow011Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 12 _ (RouteRow012Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 13 _ (RouteRow013Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 27 _ (RouteRow027Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 28 _ (RouteRow028Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 29 _ (RouteRow029Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 33 _ (RouteRow033Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 52 _ (RouteRow052Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 54 _ (RouteRow054Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 55 _ (RouteRow055Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 56 _ (RouteRow056Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 59 _ (RouteRow059Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 61 _ (RouteRow061Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 62 _ (RouteRow062Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 63 _ (RouteRow063Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 64 _ (RouteRow064Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 107 _ (RouteRow107Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 108 _ (RouteRow108Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 109 _ (RouteRow109Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 111 _ (RouteRow111Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 114 _ (RouteRow114Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 123 _ (RouteRow123Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 124 _ (RouteRow124Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 125 _ (RouteRow125Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 129 _ (RouteRow129Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 130 _ (RouteRow130Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 255 _ (RouteRow255Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 257 _ (RouteRow257Valid j) (by checked_rfl) (by checked_rfl)

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 265) : List PatternKey :=
  rowKeys (firstRoute i).1 (sizedRun flagsSize actions (firstRoute i).2 j j).2

theorem keys_eq (i j : Fin 265) (_h : i ≤ j) :
    gluingEither (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm)
      (keys i j) :=
  gluingEither_of_sized_row flagsSize actions (firstRoute i).2 i (bases (firstRoute i).1)
    (Fin.ext (firstAll i)) (rowKeys (firstRoute i).1) (rowKeys_eq (firstRoute i).1) j

end EN.Certificate.ReplayFlagActions.Block343
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block343 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block343

open EN.Certificate.ReplayGluingRows.Block343 (flagsSize)



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block343.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block343.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block343.keys (i.cast flagsSize)
    (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block343.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) := by
  have checked := EN.Certificate.ReplayFlagActions.Block343.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- Read the checked rational entry at indices of the block's flag list. -/
noncomputable def matrixAtFlags (i j : Fin block.flags.size) : ℚ :=
  EN.Certificate.ReplaySquareRows.Block343.matrixQ (i.cast flagsSize) (j.cast flagsSize)

theorem matrixAtFlags_eq (i j : Fin block.flags.size) :
    matrixAtFlags i j = replaySquareCoefficient block i.val j.val :=
  VerifiedFlagAction.matrixAtFlags_eq_of_size flagsSize
    EN.Certificate.ReplaySquareRows.Block343.matrixQ
    (replaySquareCoefficient block) EN.Certificate.ReplaySquareRows.Block343.matrixQ_eq i j

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    matrixAtFlags (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_either H w D block root flags matrixAtFlags keys
    matrixAtFlags_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms matrixAtFlags
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice matrixAtFlags (reflectUpperKeys keys)
    start count h

theorem terms_numeric : terms =
    replayBlockTerms ReplaySquareRows.Block343.matrixQ
      (reflectUpperKeys ReplayFlagActions.Block343.keys) :=
  VerifiedFlagAction.replayBlockTerms_cast flagsSize
    ReplaySquareRows.Block343.matrixQ
    ReplayFlagActions.Block343.keys

theorem termSlice_numeric (start count : ℕ) (h : start + count ≤ 265) :
    termSlice start count (flagsSize.symm ▸ h) =
      replayBlockTermsSlice ReplaySquareRows.Block343.matrixQ (reflectUpperKeys
        ReplayFlagActions.Block343.keys) start count h :=
  VerifiedFlagAction.replayBlockTermsSlice_cast flagsSize
    ReplaySquareRows.Block343.matrixQ
    ReplayFlagActions.Block343.keys start count h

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


end EN.Certificate.ReplayVerifiedBlock.Block343
end
end
end
