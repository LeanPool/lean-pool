/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock342.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock342.B0009
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock342.B0018
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock342.B0027
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block342.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericPackedRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan338345
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherGluing
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block342Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions

/-! Check gluing witnesses and assemble the verified table for block 342. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block342.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block342.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block342



open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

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
    Representatives3584.representativesPart, Representatives3616.representativesPart,
    Representatives3648.representativesPart, Representatives3680.representativesPart,
    Representatives3712.representativesPart, Representatives3744.representativesPart,
    Representatives3776.representativesPart, Representatives3808.representativesPart,
    Representatives3840.representativesPart, Representatives3872.representativesPart,
    Representatives3904.representativesPart, Representatives3936.representativesPart,
    Representatives3968.representativesPart, Representatives4000.representativesPart,
    Representatives4032.representativesPart, Representatives4064.representativesPart,
    Representatives4096.representativesPart, Representatives4128.representativesPart,
    Representatives4160.representativesPart, Representatives4192.representativesPart,
    Representatives4224.representativesPart, Representatives4256.representativesPart,
    Representatives4288.representativesPart, Representatives4320.representativesPart,
    Representatives4352.representativesPart, Representatives4384.representativesPart,
    Representatives4416.representativesPart, Representatives4448.representativesPart,
    Representatives4480.representativesPart, Representatives4512.representativesPart,
    Representatives4544.representativesPart, Representatives4576.representativesPart,
    Representatives4608.representativesPart, Representatives4640.representativesPart,
    Representatives4672.representativesPart, Representatives4704.representativesPart,
    Representatives4736.representativesPart, Representatives4768.representativesPart,
    Representatives4800.representativesPart, Representatives4832.representativesPart,
    Representatives4864.representativesPart, Representatives4896.representativesPart,
    Representatives4928.representativesPart, Representatives4960.representativesPart,
    Representatives4992.representativesPart, Representatives5024.representativesPart,
    Representatives5056.representativesPart, Representatives5088.representativesPart,
    Representatives5120.representativesPart, Representatives5152.representativesPart,
    Representatives5184.representativesPart, Representatives5216.representativesPart,
    Representatives5248.representativesPart, Representatives5280.representativesPart,
    Representatives5312.representativesPart, Representatives5344.representativesPart,
    Representatives5376.representativesPart, Representatives5408.representativesPart,
    Representatives5440.representativesPart, Representatives5472.representativesPart,
    Representatives5504.representativesPart, Representatives5536.representativesPart,
    Representatives5568.representativesPart, Representatives5600.representativesPart,
    Representatives5632.representativesPart, Representatives5664.representativesPart,
    Representatives5696.representativesPart, Representatives5728.representativesPart,
    Representatives5760.representativesPart, Representatives5792.representativesPart,
    Representatives5824.representativesPart, Representatives5856.representativesPart,
    Representatives5888.representativesPart, Representatives5920.representativesPart,
    Representatives5952.representativesPart, Representatives5984.representativesPart,
    Representatives6016.representativesPart, Representatives6048.representativesPart,
    Representatives6080.representativesPart, Representatives6112.representativesPart,
    Representatives6144.representativesPart, Representatives6176.representativesPart,
    Representatives6208.representativesPart, Representatives6240.representativesPart,
    Representatives6272.representativesPart, Representatives6304.representativesPart,
    Representatives6336.representativesPart, Representatives6368.representativesPart,
    Representatives6400.representativesPart, Representatives6432.representativesPart,
    Representatives6464.representativesPart, Representatives6496.representativesPart,
    Representatives6528.representativesPart, Representatives6560.representativesPart,
    Representatives6592.representativesPart, Representatives6624.representativesPart,
    Representatives6656.representativesPart, Representatives6688.representativesPart,
    Representatives6720.representativesPart, Representatives6752.representativesPart,
    Representatives6784.representativesPart, Representatives6816.representativesPart,
    Representatives6848.representativesPart, Representatives6880.representativesPart,
    Representatives6912.representativesPart, Representatives6944.representativesPart,
    Representatives6976.representativesPart, Representatives7008.representativesPart,
    Representatives7040.representativesPart, Representatives7072.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block342
end
end

/- EN.Certificate.ReplayFlagActions.Block342.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block342



open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction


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
/-- The data at page 3648 of the chunked certificate array. -/
def page3648 : RepresentativePage block root flagsPresent where
  representatives := Representatives3648.representativesPart
  coordinates := points3648
  checked := coordinatesOfList Representatives3648.representativesPart points3648 (by checked_rfl)
/-- The data at page 3680 of the chunked certificate array. -/
def page3680 : RepresentativePage block root flagsPresent where
  representatives := Representatives3680.representativesPart
  coordinates := points3680
  checked := coordinatesOfList Representatives3680.representativesPart points3680 (by checked_rfl)
/-- The data at page 3712 of the chunked certificate array. -/
def page3712 : RepresentativePage block root flagsPresent where
  representatives := Representatives3712.representativesPart
  coordinates := points3712
  checked := coordinatesOfList Representatives3712.representativesPart points3712 (by checked_rfl)
/-- The data at page 3744 of the chunked certificate array. -/
def page3744 : RepresentativePage block root flagsPresent where
  representatives := Representatives3744.representativesPart
  coordinates := points3744
  checked := coordinatesOfList Representatives3744.representativesPart points3744 (by checked_rfl)
/-- The data at page 3776 of the chunked certificate array. -/
def page3776 : RepresentativePage block root flagsPresent where
  representatives := Representatives3776.representativesPart
  coordinates := points3776
  checked := coordinatesOfList Representatives3776.representativesPart points3776 (by checked_rfl)
/-- The data at page 3808 of the chunked certificate array. -/
def page3808 : RepresentativePage block root flagsPresent where
  representatives := Representatives3808.representativesPart
  coordinates := points3808
  checked := coordinatesOfList Representatives3808.representativesPart points3808 (by checked_rfl)
/-- The data at page 3840 of the chunked certificate array. -/
def page3840 : RepresentativePage block root flagsPresent where
  representatives := Representatives3840.representativesPart
  coordinates := points3840
  checked := coordinatesOfList Representatives3840.representativesPart points3840 (by checked_rfl)
/-- The data at page 3872 of the chunked certificate array. -/
def page3872 : RepresentativePage block root flagsPresent where
  representatives := Representatives3872.representativesPart
  coordinates := points3872
  checked := coordinatesOfList Representatives3872.representativesPart points3872 (by checked_rfl)
/-- The data at page 3904 of the chunked certificate array. -/
def page3904 : RepresentativePage block root flagsPresent where
  representatives := Representatives3904.representativesPart
  coordinates := points3904
  checked := coordinatesOfList Representatives3904.representativesPart points3904 (by checked_rfl)
/-- The data at page 3936 of the chunked certificate array. -/
def page3936 : RepresentativePage block root flagsPresent where
  representatives := Representatives3936.representativesPart
  coordinates := points3936
  checked := coordinatesOfList Representatives3936.representativesPart points3936 (by checked_rfl)
/-- The data at page 3968 of the chunked certificate array. -/
def page3968 : RepresentativePage block root flagsPresent where
  representatives := Representatives3968.representativesPart
  coordinates := points3968
  checked := coordinatesOfList Representatives3968.representativesPart points3968 (by checked_rfl)
/-- The data at page 4000 of the chunked certificate array. -/
def page4000 : RepresentativePage block root flagsPresent where
  representatives := Representatives4000.representativesPart
  coordinates := points4000
  checked := coordinatesOfList Representatives4000.representativesPart points4000 (by checked_rfl)
/-- The data at page 4032 of the chunked certificate array. -/
def page4032 : RepresentativePage block root flagsPresent where
  representatives := Representatives4032.representativesPart
  coordinates := points4032
  checked := coordinatesOfList Representatives4032.representativesPart points4032 (by checked_rfl)
/-- The data at page 4064 of the chunked certificate array. -/
def page4064 : RepresentativePage block root flagsPresent where
  representatives := Representatives4064.representativesPart
  coordinates := points4064
  checked := coordinatesOfList Representatives4064.representativesPart points4064 (by checked_rfl)
/-- The data at page 4096 of the chunked certificate array. -/
def page4096 : RepresentativePage block root flagsPresent where
  representatives := Representatives4096.representativesPart
  coordinates := points4096
  checked := coordinatesOfList Representatives4096.representativesPart points4096 (by checked_rfl)
/-- The data at page 4128 of the chunked certificate array. -/
def page4128 : RepresentativePage block root flagsPresent where
  representatives := Representatives4128.representativesPart
  coordinates := points4128
  checked := coordinatesOfList Representatives4128.representativesPart points4128 (by checked_rfl)
/-- The data at page 4160 of the chunked certificate array. -/
def page4160 : RepresentativePage block root flagsPresent where
  representatives := Representatives4160.representativesPart
  coordinates := points4160
  checked := coordinatesOfList Representatives4160.representativesPart points4160 (by checked_rfl)
/-- The data at page 4192 of the chunked certificate array. -/
def page4192 : RepresentativePage block root flagsPresent where
  representatives := Representatives4192.representativesPart
  coordinates := points4192
  checked := coordinatesOfList Representatives4192.representativesPart points4192 (by checked_rfl)
/-- The data at page 4224 of the chunked certificate array. -/
def page4224 : RepresentativePage block root flagsPresent where
  representatives := Representatives4224.representativesPart
  coordinates := points4224
  checked := coordinatesOfList Representatives4224.representativesPart points4224 (by checked_rfl)
/-- The data at page 4256 of the chunked certificate array. -/
def page4256 : RepresentativePage block root flagsPresent where
  representatives := Representatives4256.representativesPart
  coordinates := points4256
  checked := coordinatesOfList Representatives4256.representativesPart points4256 (by checked_rfl)
/-- The data at page 4288 of the chunked certificate array. -/
def page4288 : RepresentativePage block root flagsPresent where
  representatives := Representatives4288.representativesPart
  coordinates := points4288
  checked := coordinatesOfList Representatives4288.representativesPart points4288 (by checked_rfl)
/-- The data at page 4320 of the chunked certificate array. -/
def page4320 : RepresentativePage block root flagsPresent where
  representatives := Representatives4320.representativesPart
  coordinates := points4320
  checked := coordinatesOfList Representatives4320.representativesPart points4320 (by checked_rfl)
/-- The data at page 4352 of the chunked certificate array. -/
def page4352 : RepresentativePage block root flagsPresent where
  representatives := Representatives4352.representativesPart
  coordinates := points4352
  checked := coordinatesOfList Representatives4352.representativesPart points4352 (by checked_rfl)
/-- The data at page 4384 of the chunked certificate array. -/
def page4384 : RepresentativePage block root flagsPresent where
  representatives := Representatives4384.representativesPart
  coordinates := points4384
  checked := coordinatesOfList Representatives4384.representativesPart points4384 (by checked_rfl)
/-- The data at page 4416 of the chunked certificate array. -/
def page4416 : RepresentativePage block root flagsPresent where
  representatives := Representatives4416.representativesPart
  coordinates := points4416
  checked := coordinatesOfList Representatives4416.representativesPart points4416 (by checked_rfl)
/-- The data at page 4448 of the chunked certificate array. -/
def page4448 : RepresentativePage block root flagsPresent where
  representatives := Representatives4448.representativesPart
  coordinates := points4448
  checked := coordinatesOfList Representatives4448.representativesPart points4448 (by checked_rfl)
/-- The data at page 4480 of the chunked certificate array. -/
def page4480 : RepresentativePage block root flagsPresent where
  representatives := Representatives4480.representativesPart
  coordinates := points4480
  checked := coordinatesOfList Representatives4480.representativesPart points4480 (by checked_rfl)
/-- The data at page 4512 of the chunked certificate array. -/
def page4512 : RepresentativePage block root flagsPresent where
  representatives := Representatives4512.representativesPart
  coordinates := points4512
  checked := coordinatesOfList Representatives4512.representativesPart points4512 (by checked_rfl)
/-- The data at page 4544 of the chunked certificate array. -/
def page4544 : RepresentativePage block root flagsPresent where
  representatives := Representatives4544.representativesPart
  coordinates := points4544
  checked := coordinatesOfList Representatives4544.representativesPart points4544 (by checked_rfl)
/-- The data at page 4576 of the chunked certificate array. -/
def page4576 : RepresentativePage block root flagsPresent where
  representatives := Representatives4576.representativesPart
  coordinates := points4576
  checked := coordinatesOfList Representatives4576.representativesPart points4576 (by checked_rfl)
/-- The data at page 4608 of the chunked certificate array. -/
def page4608 : RepresentativePage block root flagsPresent where
  representatives := Representatives4608.representativesPart
  coordinates := points4608
  checked := coordinatesOfList Representatives4608.representativesPart points4608 (by checked_rfl)
/-- The data at page 4640 of the chunked certificate array. -/
def page4640 : RepresentativePage block root flagsPresent where
  representatives := Representatives4640.representativesPart
  coordinates := points4640
  checked := coordinatesOfList Representatives4640.representativesPart points4640 (by checked_rfl)
/-- The data at page 4672 of the chunked certificate array. -/
def page4672 : RepresentativePage block root flagsPresent where
  representatives := Representatives4672.representativesPart
  coordinates := points4672
  checked := coordinatesOfList Representatives4672.representativesPart points4672 (by checked_rfl)
/-- The data at page 4704 of the chunked certificate array. -/
def page4704 : RepresentativePage block root flagsPresent where
  representatives := Representatives4704.representativesPart
  coordinates := points4704
  checked := coordinatesOfList Representatives4704.representativesPart points4704 (by checked_rfl)
/-- The data at page 4736 of the chunked certificate array. -/
def page4736 : RepresentativePage block root flagsPresent where
  representatives := Representatives4736.representativesPart
  coordinates := points4736
  checked := coordinatesOfList Representatives4736.representativesPart points4736 (by checked_rfl)
/-- The data at page 4768 of the chunked certificate array. -/
def page4768 : RepresentativePage block root flagsPresent where
  representatives := Representatives4768.representativesPart
  coordinates := points4768
  checked := coordinatesOfList Representatives4768.representativesPart points4768 (by checked_rfl)
/-- The data at page 4800 of the chunked certificate array. -/
def page4800 : RepresentativePage block root flagsPresent where
  representatives := Representatives4800.representativesPart
  coordinates := points4800
  checked := coordinatesOfList Representatives4800.representativesPart points4800 (by checked_rfl)
/-- The data at page 4832 of the chunked certificate array. -/
def page4832 : RepresentativePage block root flagsPresent where
  representatives := Representatives4832.representativesPart
  coordinates := points4832
  checked := coordinatesOfList Representatives4832.representativesPart points4832 (by checked_rfl)
/-- The data at page 4864 of the chunked certificate array. -/
def page4864 : RepresentativePage block root flagsPresent where
  representatives := Representatives4864.representativesPart
  coordinates := points4864
  checked := coordinatesOfList Representatives4864.representativesPart points4864 (by checked_rfl)
/-- The data at page 4896 of the chunked certificate array. -/
def page4896 : RepresentativePage block root flagsPresent where
  representatives := Representatives4896.representativesPart
  coordinates := points4896
  checked := coordinatesOfList Representatives4896.representativesPart points4896 (by checked_rfl)
/-- The data at page 4928 of the chunked certificate array. -/
def page4928 : RepresentativePage block root flagsPresent where
  representatives := Representatives4928.representativesPart
  coordinates := points4928
  checked := coordinatesOfList Representatives4928.representativesPart points4928 (by checked_rfl)
/-- The data at page 4960 of the chunked certificate array. -/
def page4960 : RepresentativePage block root flagsPresent where
  representatives := Representatives4960.representativesPart
  coordinates := points4960
  checked := coordinatesOfList Representatives4960.representativesPart points4960 (by checked_rfl)
/-- The data at page 4992 of the chunked certificate array. -/
def page4992 : RepresentativePage block root flagsPresent where
  representatives := Representatives4992.representativesPart
  coordinates := points4992
  checked := coordinatesOfList Representatives4992.representativesPart points4992 (by checked_rfl)
/-- The data at page 5024 of the chunked certificate array. -/
def page5024 : RepresentativePage block root flagsPresent where
  representatives := Representatives5024.representativesPart
  coordinates := points5024
  checked := coordinatesOfList Representatives5024.representativesPart points5024 (by checked_rfl)
/-- The data at page 5056 of the chunked certificate array. -/
def page5056 : RepresentativePage block root flagsPresent where
  representatives := Representatives5056.representativesPart
  coordinates := points5056
  checked := coordinatesOfList Representatives5056.representativesPart points5056 (by checked_rfl)
/-- The data at page 5088 of the chunked certificate array. -/
def page5088 : RepresentativePage block root flagsPresent where
  representatives := Representatives5088.representativesPart
  coordinates := points5088
  checked := coordinatesOfList Representatives5088.representativesPart points5088 (by checked_rfl)
/-- The data at page 5120 of the chunked certificate array. -/
def page5120 : RepresentativePage block root flagsPresent where
  representatives := Representatives5120.representativesPart
  coordinates := points5120
  checked := coordinatesOfList Representatives5120.representativesPart points5120 (by checked_rfl)
/-- The data at page 5152 of the chunked certificate array. -/
def page5152 : RepresentativePage block root flagsPresent where
  representatives := Representatives5152.representativesPart
  coordinates := points5152
  checked := coordinatesOfList Representatives5152.representativesPart points5152 (by checked_rfl)
/-- The data at page 5184 of the chunked certificate array. -/
def page5184 : RepresentativePage block root flagsPresent where
  representatives := Representatives5184.representativesPart
  coordinates := points5184
  checked := coordinatesOfList Representatives5184.representativesPart points5184 (by checked_rfl)
/-- The data at page 5216 of the chunked certificate array. -/
def page5216 : RepresentativePage block root flagsPresent where
  representatives := Representatives5216.representativesPart
  coordinates := points5216
  checked := coordinatesOfList Representatives5216.representativesPart points5216 (by checked_rfl)
/-- The data at page 5248 of the chunked certificate array. -/
def page5248 : RepresentativePage block root flagsPresent where
  representatives := Representatives5248.representativesPart
  coordinates := points5248
  checked := coordinatesOfList Representatives5248.representativesPart points5248 (by checked_rfl)
/-- The data at page 5280 of the chunked certificate array. -/
def page5280 : RepresentativePage block root flagsPresent where
  representatives := Representatives5280.representativesPart
  coordinates := points5280
  checked := coordinatesOfList Representatives5280.representativesPart points5280 (by checked_rfl)
/-- The data at page 5312 of the chunked certificate array. -/
def page5312 : RepresentativePage block root flagsPresent where
  representatives := Representatives5312.representativesPart
  coordinates := points5312
  checked := coordinatesOfList Representatives5312.representativesPart points5312 (by checked_rfl)
/-- The data at page 5344 of the chunked certificate array. -/
def page5344 : RepresentativePage block root flagsPresent where
  representatives := Representatives5344.representativesPart
  coordinates := points5344
  checked := coordinatesOfList Representatives5344.representativesPart points5344 (by checked_rfl)
/-- The data at page 5376 of the chunked certificate array. -/
def page5376 : RepresentativePage block root flagsPresent where
  representatives := Representatives5376.representativesPart
  coordinates := points5376
  checked := coordinatesOfList Representatives5376.representativesPart points5376 (by checked_rfl)
/-- The data at page 5408 of the chunked certificate array. -/
def page5408 : RepresentativePage block root flagsPresent where
  representatives := Representatives5408.representativesPart
  coordinates := points5408
  checked := coordinatesOfList Representatives5408.representativesPart points5408 (by checked_rfl)
/-- The data at page 5440 of the chunked certificate array. -/
def page5440 : RepresentativePage block root flagsPresent where
  representatives := Representatives5440.representativesPart
  coordinates := points5440
  checked := coordinatesOfList Representatives5440.representativesPart points5440 (by checked_rfl)
/-- The data at page 5472 of the chunked certificate array. -/
def page5472 : RepresentativePage block root flagsPresent where
  representatives := Representatives5472.representativesPart
  coordinates := points5472
  checked := coordinatesOfList Representatives5472.representativesPart points5472 (by checked_rfl)
/-- The data at page 5504 of the chunked certificate array. -/
def page5504 : RepresentativePage block root flagsPresent where
  representatives := Representatives5504.representativesPart
  coordinates := points5504
  checked := coordinatesOfList Representatives5504.representativesPart points5504 (by checked_rfl)
/-- The data at page 5536 of the chunked certificate array. -/
def page5536 : RepresentativePage block root flagsPresent where
  representatives := Representatives5536.representativesPart
  coordinates := points5536
  checked := coordinatesOfList Representatives5536.representativesPart points5536 (by checked_rfl)
/-- The data at page 5568 of the chunked certificate array. -/
def page5568 : RepresentativePage block root flagsPresent where
  representatives := Representatives5568.representativesPart
  coordinates := points5568
  checked := coordinatesOfList Representatives5568.representativesPart points5568 (by checked_rfl)
/-- The data at page 5600 of the chunked certificate array. -/
def page5600 : RepresentativePage block root flagsPresent where
  representatives := Representatives5600.representativesPart
  coordinates := points5600
  checked := coordinatesOfList Representatives5600.representativesPart points5600 (by checked_rfl)
/-- The data at page 5632 of the chunked certificate array. -/
def page5632 : RepresentativePage block root flagsPresent where
  representatives := Representatives5632.representativesPart
  coordinates := points5632
  checked := coordinatesOfList Representatives5632.representativesPart points5632 (by checked_rfl)
/-- The data at page 5664 of the chunked certificate array. -/
def page5664 : RepresentativePage block root flagsPresent where
  representatives := Representatives5664.representativesPart
  coordinates := points5664
  checked := coordinatesOfList Representatives5664.representativesPart points5664 (by checked_rfl)
/-- The data at page 5696 of the chunked certificate array. -/
def page5696 : RepresentativePage block root flagsPresent where
  representatives := Representatives5696.representativesPart
  coordinates := points5696
  checked := coordinatesOfList Representatives5696.representativesPart points5696 (by checked_rfl)
/-- The data at page 5728 of the chunked certificate array. -/
def page5728 : RepresentativePage block root flagsPresent where
  representatives := Representatives5728.representativesPart
  coordinates := points5728
  checked := coordinatesOfList Representatives5728.representativesPart points5728 (by checked_rfl)
/-- The data at page 5760 of the chunked certificate array. -/
def page5760 : RepresentativePage block root flagsPresent where
  representatives := Representatives5760.representativesPart
  coordinates := points5760
  checked := coordinatesOfList Representatives5760.representativesPart points5760 (by checked_rfl)
/-- The data at page 5792 of the chunked certificate array. -/
def page5792 : RepresentativePage block root flagsPresent where
  representatives := Representatives5792.representativesPart
  coordinates := points5792
  checked := coordinatesOfList Representatives5792.representativesPart points5792 (by checked_rfl)
/-- The data at page 5824 of the chunked certificate array. -/
def page5824 : RepresentativePage block root flagsPresent where
  representatives := Representatives5824.representativesPart
  coordinates := points5824
  checked := coordinatesOfList Representatives5824.representativesPart points5824 (by checked_rfl)
/-- The data at page 5856 of the chunked certificate array. -/
def page5856 : RepresentativePage block root flagsPresent where
  representatives := Representatives5856.representativesPart
  coordinates := points5856
  checked := coordinatesOfList Representatives5856.representativesPart points5856 (by checked_rfl)
/-- The data at page 5888 of the chunked certificate array. -/
def page5888 : RepresentativePage block root flagsPresent where
  representatives := Representatives5888.representativesPart
  coordinates := points5888
  checked := coordinatesOfList Representatives5888.representativesPart points5888 (by checked_rfl)
/-- The data at page 5920 of the chunked certificate array. -/
def page5920 : RepresentativePage block root flagsPresent where
  representatives := Representatives5920.representativesPart
  coordinates := points5920
  checked := coordinatesOfList Representatives5920.representativesPart points5920 (by checked_rfl)
/-- The data at page 5952 of the chunked certificate array. -/
def page5952 : RepresentativePage block root flagsPresent where
  representatives := Representatives5952.representativesPart
  coordinates := points5952
  checked := coordinatesOfList Representatives5952.representativesPart points5952 (by checked_rfl)
/-- The data at page 5984 of the chunked certificate array. -/
def page5984 : RepresentativePage block root flagsPresent where
  representatives := Representatives5984.representativesPart
  coordinates := points5984
  checked := coordinatesOfList Representatives5984.representativesPart points5984 (by checked_rfl)
/-- The data at page 6016 of the chunked certificate array. -/
def page6016 : RepresentativePage block root flagsPresent where
  representatives := Representatives6016.representativesPart
  coordinates := points6016
  checked := coordinatesOfList Representatives6016.representativesPart points6016 (by checked_rfl)
/-- The data at page 6048 of the chunked certificate array. -/
def page6048 : RepresentativePage block root flagsPresent where
  representatives := Representatives6048.representativesPart
  coordinates := points6048
  checked := coordinatesOfList Representatives6048.representativesPart points6048 (by checked_rfl)
/-- The data at page 6080 of the chunked certificate array. -/
def page6080 : RepresentativePage block root flagsPresent where
  representatives := Representatives6080.representativesPart
  coordinates := points6080
  checked := coordinatesOfList Representatives6080.representativesPart points6080 (by checked_rfl)
/-- The data at page 6112 of the chunked certificate array. -/
def page6112 : RepresentativePage block root flagsPresent where
  representatives := Representatives6112.representativesPart
  coordinates := points6112
  checked := coordinatesOfList Representatives6112.representativesPart points6112 (by checked_rfl)
/-- The data at page 6144 of the chunked certificate array. -/
def page6144 : RepresentativePage block root flagsPresent where
  representatives := Representatives6144.representativesPart
  coordinates := points6144
  checked := coordinatesOfList Representatives6144.representativesPart points6144 (by checked_rfl)
/-- The data at page 6176 of the chunked certificate array. -/
def page6176 : RepresentativePage block root flagsPresent where
  representatives := Representatives6176.representativesPart
  coordinates := points6176
  checked := coordinatesOfList Representatives6176.representativesPart points6176 (by checked_rfl)
/-- The data at page 6208 of the chunked certificate array. -/
def page6208 : RepresentativePage block root flagsPresent where
  representatives := Representatives6208.representativesPart
  coordinates := points6208
  checked := coordinatesOfList Representatives6208.representativesPart points6208 (by checked_rfl)
/-- The data at page 6240 of the chunked certificate array. -/
def page6240 : RepresentativePage block root flagsPresent where
  representatives := Representatives6240.representativesPart
  coordinates := points6240
  checked := coordinatesOfList Representatives6240.representativesPart points6240 (by checked_rfl)
/-- The data at page 6272 of the chunked certificate array. -/
def page6272 : RepresentativePage block root flagsPresent where
  representatives := Representatives6272.representativesPart
  coordinates := points6272
  checked := coordinatesOfList Representatives6272.representativesPart points6272 (by checked_rfl)
/-- The data at page 6304 of the chunked certificate array. -/
def page6304 : RepresentativePage block root flagsPresent where
  representatives := Representatives6304.representativesPart
  coordinates := points6304
  checked := coordinatesOfList Representatives6304.representativesPart points6304 (by checked_rfl)
/-- The data at page 6336 of the chunked certificate array. -/
def page6336 : RepresentativePage block root flagsPresent where
  representatives := Representatives6336.representativesPart
  coordinates := points6336
  checked := coordinatesOfList Representatives6336.representativesPart points6336 (by checked_rfl)
/-- The data at page 6368 of the chunked certificate array. -/
def page6368 : RepresentativePage block root flagsPresent where
  representatives := Representatives6368.representativesPart
  coordinates := points6368
  checked := coordinatesOfList Representatives6368.representativesPart points6368 (by checked_rfl)
/-- The data at page 6400 of the chunked certificate array. -/
def page6400 : RepresentativePage block root flagsPresent where
  representatives := Representatives6400.representativesPart
  coordinates := points6400
  checked := coordinatesOfList Representatives6400.representativesPart points6400 (by checked_rfl)
/-- The data at page 6432 of the chunked certificate array. -/
def page6432 : RepresentativePage block root flagsPresent where
  representatives := Representatives6432.representativesPart
  coordinates := points6432
  checked := coordinatesOfList Representatives6432.representativesPart points6432 (by checked_rfl)
/-- The data at page 6464 of the chunked certificate array. -/
def page6464 : RepresentativePage block root flagsPresent where
  representatives := Representatives6464.representativesPart
  coordinates := points6464
  checked := coordinatesOfList Representatives6464.representativesPart points6464 (by checked_rfl)
/-- The data at page 6496 of the chunked certificate array. -/
def page6496 : RepresentativePage block root flagsPresent where
  representatives := Representatives6496.representativesPart
  coordinates := points6496
  checked := coordinatesOfList Representatives6496.representativesPart points6496 (by checked_rfl)
/-- The data at page 6528 of the chunked certificate array. -/
def page6528 : RepresentativePage block root flagsPresent where
  representatives := Representatives6528.representativesPart
  coordinates := points6528
  checked := coordinatesOfList Representatives6528.representativesPart points6528 (by checked_rfl)
/-- The data at page 6560 of the chunked certificate array. -/
def page6560 : RepresentativePage block root flagsPresent where
  representatives := Representatives6560.representativesPart
  coordinates := points6560
  checked := coordinatesOfList Representatives6560.representativesPart points6560 (by checked_rfl)
/-- The data at page 6592 of the chunked certificate array. -/
def page6592 : RepresentativePage block root flagsPresent where
  representatives := Representatives6592.representativesPart
  coordinates := points6592
  checked := coordinatesOfList Representatives6592.representativesPart points6592 (by checked_rfl)
/-- The data at page 6624 of the chunked certificate array. -/
def page6624 : RepresentativePage block root flagsPresent where
  representatives := Representatives6624.representativesPart
  coordinates := points6624
  checked := coordinatesOfList Representatives6624.representativesPart points6624 (by checked_rfl)
/-- The data at page 6656 of the chunked certificate array. -/
def page6656 : RepresentativePage block root flagsPresent where
  representatives := Representatives6656.representativesPart
  coordinates := points6656
  checked := coordinatesOfList Representatives6656.representativesPart points6656 (by checked_rfl)
/-- The data at page 6688 of the chunked certificate array. -/
def page6688 : RepresentativePage block root flagsPresent where
  representatives := Representatives6688.representativesPart
  coordinates := points6688
  checked := coordinatesOfList Representatives6688.representativesPart points6688 (by checked_rfl)
/-- The data at page 6720 of the chunked certificate array. -/
def page6720 : RepresentativePage block root flagsPresent where
  representatives := Representatives6720.representativesPart
  coordinates := points6720
  checked := coordinatesOfList Representatives6720.representativesPart points6720 (by checked_rfl)
/-- The data at page 6752 of the chunked certificate array. -/
def page6752 : RepresentativePage block root flagsPresent where
  representatives := Representatives6752.representativesPart
  coordinates := points6752
  checked := coordinatesOfList Representatives6752.representativesPart points6752 (by checked_rfl)
/-- The data at page 6784 of the chunked certificate array. -/
def page6784 : RepresentativePage block root flagsPresent where
  representatives := Representatives6784.representativesPart
  coordinates := points6784
  checked := coordinatesOfList Representatives6784.representativesPart points6784 (by checked_rfl)
/-- The data at page 6816 of the chunked certificate array. -/
def page6816 : RepresentativePage block root flagsPresent where
  representatives := Representatives6816.representativesPart
  coordinates := points6816
  checked := coordinatesOfList Representatives6816.representativesPart points6816 (by checked_rfl)
/-- The data at page 6848 of the chunked certificate array. -/
def page6848 : RepresentativePage block root flagsPresent where
  representatives := Representatives6848.representativesPart
  coordinates := points6848
  checked := coordinatesOfList Representatives6848.representativesPart points6848 (by checked_rfl)
/-- The data at page 6880 of the chunked certificate array. -/
def page6880 : RepresentativePage block root flagsPresent where
  representatives := Representatives6880.representativesPart
  coordinates := points6880
  checked := coordinatesOfList Representatives6880.representativesPart points6880 (by checked_rfl)
/-- The data at page 6912 of the chunked certificate array. -/
def page6912 : RepresentativePage block root flagsPresent where
  representatives := Representatives6912.representativesPart
  coordinates := points6912
  checked := coordinatesOfList Representatives6912.representativesPart points6912 (by checked_rfl)
/-- The data at page 6944 of the chunked certificate array. -/
def page6944 : RepresentativePage block root flagsPresent where
  representatives := Representatives6944.representativesPart
  coordinates := points6944
  checked := coordinatesOfList Representatives6944.representativesPart points6944 (by checked_rfl)
/-- The data at page 6976 of the chunked certificate array. -/
def page6976 : RepresentativePage block root flagsPresent where
  representatives := Representatives6976.representativesPart
  coordinates := points6976
  checked := coordinatesOfList Representatives6976.representativesPart points6976 (by checked_rfl)
/-- The data at page 7008 of the chunked certificate array. -/
def page7008 : RepresentativePage block root flagsPresent where
  representatives := Representatives7008.representativesPart
  coordinates := points7008
  checked := coordinatesOfList Representatives7008.representativesPart points7008 (by checked_rfl)
/-- The data at page 7040 of the chunked certificate array. -/
def page7040 : RepresentativePage block root flagsPresent where
  representatives := Representatives7040.representativesPart
  coordinates := points7040
  checked := coordinatesOfList Representatives7040.representativesPart points7040 (by checked_rfl)
/-- The data at page 7072 of the chunked certificate array. -/
def page7072 : RepresentativePage block root flagsPresent where
  representatives := Representatives7072.representativesPart
  coordinates := points7072
  checked := coordinatesOfList Representatives7072.representativesPart points7072 (by checked_rfl)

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
    page3456, page3488, page3520, page3552, page3584, page3616, page3648, page3680, page3712,
    page3744, page3776, page3808, page3840, page3872, page3904, page3936, page3968, page4000,
    page4032, page4064, page4096, page4128, page4160, page4192, page4224, page4256, page4288,
    page4320, page4352, page4384, page4416, page4448, page4480, page4512, page4544, page4576,
    page4608, page4640, page4672, page4704, page4736, page4768, page4800, page4832, page4864,
    page4896, page4928, page4960, page4992, page5024, page5056, page5088, page5120, page5152,
    page5184, page5216, page5248, page5280, page5312, page5344, page5376, page5408, page5440,
    page5472, page5504, page5536, page5568, page5600, page5632, page5664, page5696, page5728,
    page5760, page5792, page5824, page5856, page5888, page5920, page5952, page5984, page6016,
    page6048, page6080, page6112, page6144, page6176, page6208, page6240, page6272, page6304,
    page6336, page6368, page6400, page6432, page6464, page6496, page6528, page6560, page6592,
    page6624, page6656, page6688, page6720, page6752, page6784, page6816, page6848, page6880,
    page6912, page6944, page6976, page7008, page7040, page7072]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := by
  checked_rfl


theorem numericPages_eq : numericPages = representativePages.map (fun page => page.coordinates)
    := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block342
end
end
end

/- EN.Certificate.ReplayFlagActions.Block342.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block342.PackedCoordinates -/
section
namespace EN.Certificate.ReplayFlagActions.Block342



open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "929437324416785344358979482239537633705381326842394744523400443672889\
    5018757949639007258143021457727337699130354619432533544800647101430056769054771242623097\
    9647339573232671521497026263764476226267187379026392394517288738935542894342798067903027\
    3901266212528126113519664520499000633068710380332420879772571143840599198088413698459561\
    2084719838703496913980097784729009768951306057436648421792307801148526940988690486186003\
    0263543748736914322312985557727382238847032325126080912850300891692768288969815437019654\
    8955946977774750615706902903750100012473006829715113267440019030164973087009907000405767\
    7766285691964450859988114592692592946755539788387963713199018083196044586851183943520421\
    5391655023803805761476230517527091162345588030790151984650239603384651077910060563391111\
    527242243928361258436148059420993826135737857")
    ,
    (certificateNumeral% "932541524941017112173918474693565946866127916927754473430279122030293\
    9214027110900961039952455320220382028728509494291118490335994176799398039082277672238466\
    1239322015561974570493605991362414756380535704788366130667564840224270612121372236622569\
    8773654603983246551907863065852711073219454235713270304960081343562469541725073705588202\
    4394443921502700977149660655980170848197504323985871669558193878353613618654465233169722\
    9886593339136505392392913439732521217100831754376504063919305820363008677451433654905118\
    9386367973740391480762822584484935876600575415952140615625268864200204647540871300090681\
    0641742053470791675646263568748599689093314321472296394856354655597005715235351622341593\
    1066293978059482648676345311294852873818912954551411827335498365852915594986349244797839\
    498534553001910238957122978776174268248228864")]

theorem packedPart0 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (0 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (0 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (0 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart1 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (1 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (1 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (1 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart2 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (2 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (2 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (2 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart3 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (3 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (3 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (3 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart4 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (4 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (4 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (4 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart5 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (5 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (5 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (5 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart6 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (6 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (6 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (6 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart7 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (7 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (7 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (7 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart8 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (8 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (8 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (8 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart9 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (9 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (9 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (9 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart10 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (10 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (10 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (10 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart11 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (11 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (11 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (11 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart12 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (12 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (12 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (12 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart13 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (13 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (13 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (13 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart14 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (14 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (14 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (14 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart15 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (15 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (15 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (15 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart16 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (16 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (16 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (16 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart17 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (17 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (17 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (17 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart18 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (18 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (18 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (18 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel

theorem packedImages_eq (g : Fin 2) : ∀ i : Fin 302,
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
  · exact packedPart17 g
  · exact packedPart18 g

end EN.Certificate.ReplayFlagActions.Block342
end

/- EN.Certificate.ReplayFlagActions.Block342.Routes000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;1:0;2:;3:;4:;5:;6:;7:;8:;7:1;8:1;9:;\
    10:;11:;12:;13:;14:;15:;16:;17:;18:;19:;18:1;19:1;20:;21:;22:;23:;24:;25:;26:;27:;28:;28:1\
    \x3b29:;30:;31:;32:;33:;34:;35:;36:;37:;38:;39:;40:;41:;42:;43:;44:;45:;46:;47:;48:;49:;50\
    :;51:;52:;53:;54:;55:;56:;57:;58:;59:;60:;61:;62:;63:;64:;65:;66:;67:;68:;69:;70:;71:;34:1\
    \x3b35:1;38:1;39:1;36:1;37:1;40:1;41:1;42:1;43:1;44:1;45:1;46:1;47:1;49:1;48:1;50:1;51:1;5\
    2:1;53:1;54:1;55:1;57:1;56:1;58:1;59:1;60:1;61:1;62:1;63:1;65:1;64:1;66:1;67:1;68:1;69:1;7\
    0:1;71:1;72:;73:;73:1;74:;75:;76:;77:;77:1;78:;79:;79:1;80:;81:;82:;83:;84:;84:1;85:;86:;8\
    6:1;87:;88:;89:;90:;91:;91:1;92:;93:;93:1;94:;95:;96:;97:;98:;99:;99:1;100:;101:;102:;103:\
    \x3b102:1;103:1;104:;105:;106:;107:;108:;109:;110:;111:;112:;112:1;113:;114:;115:;116:;117\
    :;118:;119:;119:1;120:;121:;122:;123:;124:;125:;126:;126:1;127:;128:;129:;130:;131:;132:;1\
    33:;134:;135:;136:;137:;138:;139:;140:;141:;142:;143:;144:;145:;146:;147:;148:;149:;150:;1\
    51:;152:;153:;154:;155:;156:;157:;158:;159:;160:;161:;162:;163:;164:;165:;166:;167:;168:;1\
    33:1;135:1;134:1;136:1;137:1;138:1;139:1;140:1;141:1;143:1;142:1;144:1;145:1;146:1;147:1;1\
    48:1;149:1;150:1;152:1;151:1;153:1;154:1;155:1;156:1;157:1;158:1;159:1;161:1;160:1;162:1;1\
    63:1;164:1;165:1;166:1;167:1;168:1;169:;170:;170:1;171:;172:;173:;174:;174:1;175:;176:;177\
    :;177:1;178:;179:;180:;181:;182:;182:1;183:;184:;185:;185:1;186:;187:;188:;189:;190:;190:1\
    \x3b191:;192:;193:;193:1;194:;195:;196:;197:;198:;199:;199:1;200:"
/-- The recorded number of reversed routes for row 000. -/
def RouteRow000Reversals : ℕ := 4

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 302) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow000Reversals j.val == 1)
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 302, RouteRow000Check j :=
  Scan338345.checkRow (w := 302) RouteRow000 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow000Reversals j == 1)
    (0, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 2) := doubleRoutes% "3:;4:10;4:0;3:00;201:;202:;203:;204:;205:;\
    206:;205:1;206:1;203:00;204:00;207:;208:;209:;210:;211:;212:;213:;214:;215:;214:1;215:1;21\
    6:;217:;218:;219:;220:;221:;222:;223:;224:;224:1;225:;226:;227:;228:;229:;230:;231:;232:;2\
    33:;234:;235:;230:100;231:100;236:;237:;238:;239:;240:;241:;242:;243:;241:100;244:;245:;24\
    6:;247:;248:;249:;250:;251:;252:;253:;254:;255:;256:;257:;258:;259:;260:;261:;262:;263:;26\
    4:;230:1;231:1;234:1;235:1;232:1;233:1;230:00;231:00;236:1;237:1;238:1;239:1;240:1;241:1;2\
    43:1;242:1;241:00;244:1;245:1;246:1;247:1;248:1;250:1;249:1;251:1;252:1;253:1;254:1;255:1;\
    256:1;258:1;257:1;259:1;260:1;261:1;262:1;263:1;264:1;265:;266:;266:1;265:00;267:;268:;269\
    :;269:1;270:;271:;271:1;270:00;272:;273:;274:;275:;275:1;276:;277:;277:1;278:;279:;280:;28\
    1:;282:;282:1;283:;284:;284:1;285:;286:;287:;288:;289:;290:;290:1;216:00;217:00;214:100;21\
    5:100;214:00;215:00;212:00;213:00;218:00;219:00;221:00;222:00;220:00;225:00;224:100;224:00\
    \x3b223:00;226:00;227:00;229:00;228:00;291:;292:;292:1;291:00;293:;294:;295:;294:00;296:;2\
    97:;297:1;296:00;298:;299:;300:;301:;300:00;251:100;249:100;250:100;248:100;252:100;254:10\
    0;255:100;253:100;259:100;257:100;258:100;256:100;260:100;261:100;263:100;264:100;262:100;\
    302:;303:;304:;302:100;305:;306:;307:;308:;306:100;309:;310:;311:;309:100;312:;313:;314:;3\
    15:;316:;314:100;251:00;250:00;249:00;248:00;252:00;254:00;255:00;253:00;259:00;258:00;257\
    :00;256:00;260:00;261:00;263:00;264:00;262:00;302:1;304:1;303:1;302:00;305:1;306:1;307:1;3\
    08:1;306:00;309:1;311:1;310:1;309:00;312:1;313:1;314:1;315:1;316:1;314:00;278:00;277:100;2\
    77:00;276:00;279:00;281:00;282:100;282:00;280:00;285:00;284:100;284:00;283:00;286:00;287:0\
    0;289:00;290:100;290:00;288:00;317:;318:;318:1;317:00;319:;320:;321:;322:;322:1;320:00;323\
    :;324:;324:1;323:00;325:;326:;327:;328:;329:;329:1;327:00"
/-- The recorded number of reversed routes for row 004. -/
def RouteRow004Reversals : ℕ := 15

/-- The route validity condition for a column of row 004. -/
abbrev RouteRow004Check (j : Fin 302) : Prop :=
  let route := (RouteRow004[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow004Reversals j.val == 1)
    (4, 0 + j.val) = true

theorem RouteRow004OK : ∀ j : Fin 302, RouteRow004Check j :=
  Scan338345.checkRow (w := 302) RouteRow004 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow004Reversals j == 1)
    (4, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "5:;7:10;7:0;9:00;203:;205:0;330:;331:;332:\
    \x3b333:;332:0;333:1;334:;335:;336:;337:;338:;339:;340:;341:;342:;343:;344:;343:1;344:1;34\
    5:;346:;347:;348:;349:;350:;351:;352:;353:;353:1;354:;355:;356:;357:;358:;359:;360:;361:;3\
    62:;363:;364:;365:;366:;367:;368:;369:;370:;371:;372:;373:;374:;375:;376:;377:;378:;379:;3\
    80:;381:;382:;383:;384:;385:;386:;387:;388:;389:;390:;391:;392:;393:;394:;395:;396:;359:1;\
    360:1;363:1;364:1;361:1;362:1;365:1;366:1;367:1;368:1;369:1;370:1;371:1;372:1;374:1;373:1;\
    375:1;376:1;377:1;378:1;379:1;380:1;382:1;381:1;383:1;384:1;385:1;386:1;387:1;388:1;390:1;\
    389:1;391:1;392:1;393:1;394:1;395:1;396:1;397:;398:;398:1;399:;400:;401:;402:;402:1;403:;4\
    04:;404:1;405:;406:;407:;408:;409:;409:1;410:;411:;411:1;412:;413:;414:;415:;416:;416:1;41\
    7:;418:;418:1;419:;420:;421:;422:;423:;424:;424:1;425:;426:;427:;428:;427:1;428:1;429:;430\
    :;431:;432:;433:;434:;435:;436:;437:;437:1;438:;439:;440:;441:;442:;443:;444:;444:1;445:;4\
    46:;447:;448:;449:;450:;451:;451:1;452:;453:;454:;455:;456:;457:;458:;459:;460:;461:;462:;\
    463:;464:;465:;466:;467:;468:;469:;470:;471:;472:;473:;474:;475:;476:;477:;478:;479:;480:;\
    481:;482:;483:;484:;485:;486:;487:;488:;489:;490:;491:;492:;493:;458:1;460:1;459:1;461:1;4\
    62:1;463:1;464:1;465:1;466:1;468:1;467:1;469:1;470:1;471:1;472:1;473:1;474:1;475:1;477:1;4\
    76:1;478:1;479:1;480:1;481:1;482:1;483:1;484:1;486:1;485:1;487:1;488:1;489:1;490:1;491:1;4\
    92:1;493:1;494:;495:;495:1;496:;497:;498:;499:;499:1;500:;501:;502:;502:1;503:;504:;505:;5\
    06:;507:;507:1;508:;509:;510:;510:1;511:;512:;513:;514:;515:;515:1;516:;517:;518:;518:1;51\
    9:;520:;521:;522:;523:;524:;524:1;525:"
/-- The recorded number of reversed routes for row 006. -/
def RouteRow006Reversals : ℕ := 1087

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 302) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow006Reversals j.val == 1)
    (6, 0 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 302, RouteRow006Check j :=
  Scan338345.checkRow (w := 302) RouteRow006 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow006Reversals j == 1)
    (6, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "6:;8:10;8:0;10:00;204:;206:0;331:;526:;333\
    :10;527:;333:0;527:0;335:00;528:;529:;530:;531:;532:;533:;534:;535:;536:;537:;536:1;537:1;\
    538:;539:;540:;541:;542:;543:;544:;545:;546:;546:1;547:;548:;549:;550:;551:;552:;553:;554:\
    \x3b555:;556:;557:;558:;559:;560:;561:;562:;563:;564:;565:;566:;567:;568:;569:;570:;571:;5\
    72:;573:;574:;575:;576:;577:;578:;579:;580:;581:;582:;583:;584:;585:;586:;587:;588:;589:;5\
    52:1;553:1;556:1;557:1;554:1;555:1;558:1;559:1;560:1;561:1;562:1;563:1;564:1;565:1;567:1;5\
    66:1;568:1;569:1;570:1;571:1;572:1;573:1;575:1;574:1;576:1;577:1;578:1;579:1;580:1;581:1;5\
    83:1;582:1;584:1;585:1;586:1;587:1;588:1;589:1;590:;591:;591:1;592:;593:;594:;595:;595:1;5\
    96:;597:;597:1;598:;599:;600:;601:;602:;602:1;603:;604:;604:1;605:;606:;607:;608:;609:;609\
    :1;610:;611:;611:1;612:;613:;614:;615:;616:;617:;617:1;618:;619:;620:;621:;620:1;621:1;622\
    :;623:;624:;625:;626:;627:;628:;629:;630:;630:1;631:;632:;633:;634:;635:;636:;637:;637:1;6\
    38:;639:;640:;641:;642:;643:;644:;644:1;645:;646:;647:;648:;649:;650:;651:;652:;653:;654:;\
    655:;656:;657:;658:;659:;660:;661:;662:;663:;664:;665:;666:;667:;668:;669:;670:;671:;672:;\
    673:;674:;675:;676:;677:;678:;679:;680:;681:;682:;683:;684:;685:;686:;651:1;653:1;652:1;65\
    4:1;655:1;656:1;657:1;658:1;659:1;661:1;660:1;662:1;663:1;664:1;665:1;666:1;667:1;668:1;67\
    0:1;669:1;671:1;672:1;673:1;674:1;675:1;676:1;677:1;679:1;678:1;680:1;681:1;682:1;683:1;68\
    4:1;685:1;686:1;687:;688:;688:1;689:;690:;691:;692:;692:1;693:;694:;695:;695:1;696:;697:;6\
    98:;699:;700:;700:1;701:;702:;703:;703:1;704:;705:;706:;707:;708:;708:1;709:;710:;711:;711\
    :1;712:;713:;714:;715:;716:;717:;717:1;718:"
/-- The recorded number of reversed routes for row 007. -/
def RouteRow007Reversals : ℕ := 7551

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 302) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow007Reversals j.val == 1)
    (7, 0 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 302, RouteRow007Check j :=
  Scan338345.checkRow (w := 302) RouteRow007 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow007Reversals j == 1)
    (7, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 2) := doubleRoutes% "11:;11:10;11:0;11:00;207:;207:0;336:;529:;\
    336:10;529:10;336:0;529:0;336:00;529:00;719:;720:;721:;720:0;721:0;722:;723:;724:;725:;724\
    :1;725:1;726:;727:;728:;729:;730:;731:;732:;733:;734:;734:1;735:;736:;737:;738:;739:;724:1\
    0;725:10;722:10;723:10;726:10;727:10;724:000;725:000;731:10;732:10;728:10;729:10;730:10;73\
    4:10;733:10;735:10;734:000;736:10;739:10;737:10;738:10;740:;740:10;741:;741:10;742:;743:;7\
    42:10;743:10;744:;744:10;745:;745:10;746:;747:;748:;747:10;748:10;724:0;725:0;726:0;727:0;\
    722:0;723:0;724:01;725:01;731:0;732:0;728:0;729:0;730:0;734:0;735:0;733:0;734:01;736:0;739\
    :0;737:0;738:0;740:1;741:1;740:0;741:0;742:1;743:1;742:0;743:0;744:1;745:1;744:0;745:0;746\
    :0;747:1;748:1;747:0;748:0;749:;750:;750:1;749:00;751:;752:;753:;753:1;754:;755:;755:1;754\
    :00;756:;757:;758:;759:;759:1;760:;761:;761:1;762:;763:;764:;765:;766:;766:1;767:;768:;768\
    :1;769:;770:;771:;772:;773:;774:;774:1;726:00;727:00;724:100;725:100;724:00;725:00;722:00;\
    723:00;728:00;729:00;731:00;732:00;730:00;735:00;734:100;734:00;733:00;736:00;737:00;739:0\
    0;738:00;750:0;749:10;749:0;750:01;752:0;753:0;751:0;753:01;755:0;754:10;754:0;755:01;756:\
    0;758:0;759:0;757:0;759:01;741:000;740:000;741:100;740:100;742:100;742:000;743:000;743:100\
    \x3b745:000;744:000;745:100;744:100;746:000;747:100;747:000;748:000;748:100;761:10;760:10;\
    762:10;761:000;765:10;766:10;763:10;764:10;766:000;768:10;767:10;769:10;768:000;770:10;773\
    :10;774:10;771:10;772:10;774:000;741:01;741:00;740:01;740:00;742:00;742:01;743:01;743:00;7\
    45:01;745:00;744:01;744:00;746:00;747:00;747:01;748:01;748:00;761:0;762:0;760:0;761:01;765\
    :0;766:0;763:0;764:0;766:01;768:0;769:0;767:0;768:01;770:0;773:0;774:0;771:0;772:0;774:01;\
    762:00;761:100;761:00;760:00;763:00;765:00;766:100;766:00;764:00;769:00;768:100;768:00;767\
    :00;770:00;771:00;773:00;774:100;774:00;772:00;775:;775:10;775:0;775:00;776:;777:;776:0;77\
    7:10;777:0;777:00;778:;778:10;778:0;778:00;779:;780:;781:;780:0;781:10;781:0;781:00"
/-- The recorded number of reversed routes for row 014. -/
def RouteRow014Reversals : ℕ := 16383

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 302) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow014Reversals j.val == 1)
    (14, 0 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 302, RouteRow014Check j :=
  Scan338345.checkRow (w := 302) RouteRow014 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow014Reversals j == 1)
    (14, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 015. -/
def RouteRow015 : Array (Route 2) := doubleRoutes% "12:;14:10;14:0;12:00;208:;210:0;337:;530:;\
    339:10;532:10;339:0;532:0;337:00;530:00;720:;782:;783:;784:;785:;786:;787:;788:;789:;788:1\
    \x3b789:1;790:;791:;792:;793:;794:;795:;796:;797:;798:;798:1;799:;800:;801:;802:;803:;804:\
    \x3b805:;806:;807:;808:;809:;804:100;805:100;810:;811:;812:;813:;814:;815:;816:;817:;815:1\
    00;818:;819:;820:;821:;822:;823:;824:;825:;826:;827:;828:;829:;830:;831:;832:;833:;834:;83\
    5:;836:;837:;838:;804:1;805:1;808:1;809:1;806:1;807:1;804:00;805:00;810:1;811:1;812:1;813:\
    1;814:1;815:1;817:1;816:1;815:00;818:1;819:1;820:1;821:1;822:1;824:1;823:1;825:1;826:1;827\
    :1;828:1;829:1;830:1;832:1;831:1;833:1;834:1;835:1;836:1;837:1;838:1;839:;840:;840:1;839:0\
    0;841:;842:;843:;843:1;844:;845:;845:1;844:00;846:;847:;848:;849:;849:1;850:;851:;851:1;85\
    2:;853:;854:;855:;856:;856:1;857:;858:;858:1;859:;860:;861:;862:;863:;864:;864:1;790:00;79\
    1:00;788:100;789:100;788:00;789:00;786:00;787:00;792:00;793:00;795:00;796:00;794:00;799:00\
    \x3b798:100;798:00;797:00;800:00;801:00;803:00;802:00;865:;866:;866:1;865:00;867:;868:;869\
    :;868:00;870:;871:;871:1;870:00;872:;873:;874:;875:;874:00;825:100;823:100;824:100;822:100\
    \x3b826:100;828:100;829:100;827:100;833:100;831:100;832:100;830:100;834:100;835:100;837:10\
    0;838:100;836:100;876:;877:;878:;876:100;879:;880:;881:;882:;880:100;883:;884:;885:;883:10\
    0;886:;887:;888:;889:;890:;888:100;825:00;824:00;823:00;822:00;826:00;828:00;829:00;827:00\
    \x3b833:00;832:00;831:00;830:00;834:00;835:00;837:00;838:00;836:00;876:1;878:1;877:1;876:0\
    0;879:1;880:1;881:1;882:1;880:00;883:1;885:1;884:1;883:00;886:1;887:1;888:1;889:1;890:1;88\
    8:00;852:00;851:100;851:00;850:00;853:00;855:00;856:100;856:00;854:00;859:00;858:100;858:0\
    0;857:00;860:00;861:00;863:00;864:100;864:00;862:00;891:;892:;892:1;891:00;893:;894:;895:;\
    896:;896:1;894:00;897:;898:;898:1;897:00;899:;900:;901:;902:;903:;903:1;901:00"
/-- The recorded number of reversed routes for row 015. -/
def RouteRow015Reversals : ℕ := 32767

/-- The route validity condition for a column of row 015. -/
abbrev RouteRow015Check (j : Fin 302) : Prop :=
  let route := (RouteRow015[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow015Reversals j.val == 1)
    (15, 0 + j.val) = true

theorem RouteRow015OK : ∀ j : Fin 302, RouteRow015Check j :=
  Scan338345.checkRow (w := 302) RouteRow015 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow015Reversals j == 1)
    (15, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 016. -/
def RouteRow016 : Array (Route 2) := doubleRoutes% "13:;15:10;15:0;13:00;209:;211:0;338:;531:;\
    340:10;533:10;340:0;533:0;338:00;531:00;721:;783:;904:;785:0;905:;906:;907:;908:;909:;908:\
    1;909:1;910:;911:;912:;913:;914:;915:;916:;917:;918:;918:1;919:;920:;921:;922:;923:;924:;9\
    25:;926:;927:;928:;929:;924:100;925:100;930:;931:;932:;933:;934:;935:;936:;937:;935:100;93\
    8:;939:;940:;941:;942:;943:;944:;945:;946:;947:;948:;949:;950:;951:;952:;953:;954:;955:;95\
    6:;957:;958:;924:1;925:1;928:1;929:1;926:1;927:1;924:00;925:00;930:1;931:1;932:1;933:1;934\
    :1;935:1;937:1;936:1;935:00;938:1;939:1;940:1;941:1;942:1;944:1;943:1;945:1;946:1;947:1;94\
    8:1;949:1;950:1;952:1;951:1;953:1;954:1;955:1;956:1;957:1;958:1;959:;960:;960:1;959:00;961\
    :;962:;963:;963:1;964:;965:;965:1;964:00;966:;967:;968:;969:;969:1;970:;971:;971:1;972:;97\
    3:;974:;975:;976:;976:1;977:;978:;978:1;979:;980:;981:;982:;983:;984:;984:1;910:00;911:00;\
    908:100;909:100;908:00;909:00;906:00;907:00;912:00;913:00;915:00;916:00;914:00;919:00;918:\
    100;918:00;917:00;920:00;921:00;923:00;922:00;985:;986:;986:1;985:00;987:;988:;989:;988:00\
    \x3b990:;991:;991:1;990:00;992:;993:;994:;995:;994:00;945:100;943:100;944:100;942:100;946:\
    100;948:100;949:100;947:100;953:100;951:100;952:100;950:100;954:100;955:100;957:100;958:10\
    0;956:100;996:;997:;998:;996:100;999:;1000:;1001:;1002:;1000:100;1003:;1004:;1005:;1003:10\
    0;1006:;1007:;1008:;1009:;1010:;1008:100;945:00;944:00;943:00;942:00;946:00;948:00;949:00;\
    947:00;953:00;952:00;951:00;950:00;954:00;955:00;957:00;958:00;956:00;996:1;998:1;997:1;99\
    6:00;999:1;1000:1;1001:1;1002:1;1000:00;1003:1;1005:1;1004:1;1003:00;1006:1;1007:1;1008:1;\
    1009:1;1010:1;1008:00;972:00;971:100;971:00;970:00;973:00;975:00;976:100;976:00;974:00;979\
    :00;978:100;978:00;977:00;980:00;981:00;983:00;984:100;984:00;982:00;1011:;1012:;1012:1;10\
    11:00;1013:;1014:;1015:;1016:;1016:1;1014:00;1017:;1018:;1018:1;1017:00;1019:;1020:;1021:;\
    1022:;1023:;1023:1;1021:00"
/-- The recorded number of reversed routes for row 016. -/
def RouteRow016Reversals : ℕ := 196607

/-- The route validity condition for a column of row 016. -/
abbrev RouteRow016Check (j : Fin 302) : Prop :=
  let route := (RouteRow016[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow016Reversals j.val == 1)
    (16, 0 + j.val) = true

theorem RouteRow016OK : ∀ j : Fin 302, RouteRow016Check j :=
  Scan338345.checkRow (w := 302) RouteRow016 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow016Reversals j == 1)
    (16, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 019. -/
def RouteRow019 : Array (Route 2) := doubleRoutes% "16:;36:10;36:0;104:00;212:;232:0;341:;534:\
    \x3b361:10;554:10;361:0;554:0;429:00;622:00;722:;786:;906:;806:0;926:0;1024:;1025:;1026:;1\
    027:;1026:1;1027:1;1028:;1029:;1030:;1031:;1032:;1033:;1034:;1035:;1036:;1036:1;1037:;1038\
    :;1039:;1040:;1041:;1042:;1043:;1044:;1045:;1046:;1047:;1048:;1049:;1050:;1051:;1052:;1053\
    :;1054:;1055:;1056:;1057:;1058:;1059:;1060:;1061:;1062:;1063:;1064:;1065:;1066:;1067:;1068\
    :;1069:;1070:;1071:;1072:;1073:;1074:;1075:;1076:;1077:;1078:;1079:;1042:1;1043:1;1046:1;1\
    047:1;1044:0;1045:1;1048:1;1049:1;1050:1;1051:1;1052:1;1053:1;1054:1;1055:1;1057:1;1056:1;\
    1058:1;1059:1;1060:1;1061:1;1062:1;1063:1;1065:1;1064:1;1066:1;1067:1;1068:1;1069:1;1070:1\
    \x3b1071:1;1073:1;1072:1;1074:1;1075:1;1076:1;1077:1;1078:1;1079:1;1080:;1081:;1081:1;1082\
    :;1083:;1084:;1085:;1085:1;1086:;1087:;1087:1;1088:;1089:;1090:;1091:;1092:;1092:1;1093:;1\
    094:;1094:1;1095:;1096:;1097:;1098:;1099:;1099:1;1100:;1101:;1101:1;1102:;1103:;1104:;1105\
    :;1106:;1107:;1107:1;1108:;1109:;1110:;1111:;1110:1;1111:1;1112:;1113:;1114:;1115:;1116:;1\
    117:;1118:;1119:;1120:;1120:1;1121:;1122:;1123:;1124:;1125:;1126:;1127:;1127:1;1128:;1129:\
    \x3b1130:;1131:;1132:;1133:;1134:;1134:1;1135:;1136:;1137:;1138:;1139:;1140:;1141:;1142:;1\
    143:;1144:;1145:;1146:;1147:;1148:;1149:;1150:;1151:;1152:;1153:;1154:;1155:;1156:;1157:;1\
    158:;1159:;1160:;1161:;1162:;1163:;1164:;1165:;1166:;1167:;1168:;1169:;1170:;1171:;1172:;1\
    173:;1174:;1175:;1176:;1141:1;1143:1;1142:1;1144:1;1145:1;1146:1;1147:1;1148:1;1149:1;1151\
    :1;1150:1;1152:1;1153:1;1154:1;1155:1;1156:1;1157:1;1158:1;1160:1;1159:1;1161:1;1162:1;116\
    3:1;1164:1;1165:1;1166:1;1167:1;1169:1;1168:1;1170:1;1171:1;1172:1;1173:1;1174:1;1175:1;11\
    76:1;1177:;1178:;1178:1;1179:;1180:;1181:;1182:;1182:1;1183:;1184:;1185:;1185:1;1186:;1187\
    :;1188:;1189:;1190:;1190:1;1191:;1192:;1193:;1193:1;1194:;1195:;1196:;1197:;1198:;1198:1;1\
    199:;1200:;1201:;1201:1;1202:;1203:;1204:;1205:;1206:;1207:;1207:1;1208:"
/-- The recorded number of reversed routes for row 019. -/
def RouteRow019Reversals : ℕ := 4835703278458516699348991

/-- The route validity condition for a column of row 019. -/
abbrev RouteRow019Check (j : Fin 302) : Prop :=
  let route := (RouteRow019[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow019Reversals j.val == 1)
    (19, 0 + j.val) = true

theorem RouteRow019OK : ∀ j : Fin 302, RouteRow019Check j :=
  Scan338345.checkRow (w := 302) RouteRow019 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow019Reversals j == 1)
    (19, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 020. -/
def RouteRow020 : Array (Route 2) := doubleRoutes% "17:;37:10;37:0;105:00;213:;233:0;342:;535:\
    \x3b362:10;555:10;362:0;555:0;430:00;623:00;723:;787:;907:;807:0;927:0;1025:;1209:;1210:;1\
    211:;1210:1;1211:1;1212:;1213:;1214:;1215:;1216:;1217:;1218:;1219:;1220:;1220:1;1221:;1222\
    :;1223:;1224:;1225:;1226:;1227:;1045:10;1228:;1229:;1230:;1231:;1232:;1233:;1234:;1235:;12\
    36:;1237:;1238:;1239:;1240:;1241:;1242:;1243:;1244:;1245:;1246:;1247:;1248:;1249:;1250:;12\
    51:;1252:;1253:;1254:;1255:;1256:;1257:;1258:;1259:;1260:;1261:;1262:;1226:1;1227:1;1229:1\
    \x3b1230:1;1045:0;1228:0;1231:1;1232:1;1233:1;1234:1;1235:1;1236:1;1237:1;1238:1;1240:1;12\
    39:1;1241:1;1242:1;1243:1;1244:1;1245:1;1246:1;1248:1;1247:1;1249:1;1250:1;1251:1;1252:1;1\
    253:1;1254:1;1256:1;1255:1;1257:1;1258:1;1259:1;1260:1;1261:1;1262:1;1263:;1264:;1264:1;12\
    65:;1266:;1267:;1268:;1268:1;1269:;1270:;1270:1;1271:;1272:;1273:;1274:;1275:;1275:1;1276:\
    \x3b1277:;1277:1;1278:;1279:;1280:;1281:;1282:;1282:1;1283:;1284:;1284:1;1285:;1286:;1287:\
    \x3b1288:;1289:;1290:;1290:1;1291:;1292:;1293:;1294:;1293:1;1294:1;1113:00;1295:;1296:;129\
    7:;1298:;1299:;1300:;1301:;1302:;1302:1;1303:;1304:;1305:;1306:;1307:;1308:;1309:;1309:1;1\
    310:;1311:;1312:;1313:;1314:;1315:;1316:;1316:1;1317:;1318:;1319:;1320:;1321:;1322:;1323:;\
    1324:;1325:;1326:;1327:;1328:;1329:;1330:;1331:;1332:;1333:;1334:;1335:;1336:;1337:;1338:;\
    1339:;1340:;1341:;1342:;1343:;1344:;1345:;1346:;1347:;1348:;1349:;1350:;1351:;1352:;1353:;\
    1354:;1355:;1356:;1357:;1358:;1323:1;1325:1;1324:1;1326:1;1327:1;1328:1;1329:1;1330:1;1331\
    :1;1333:1;1332:1;1334:1;1335:1;1336:1;1337:1;1338:1;1339:1;1340:1;1342:1;1341:1;1343:1;134\
    4:1;1345:1;1346:1;1347:1;1348:1;1349:1;1351:1;1350:1;1352:1;1353:1;1354:1;1355:1;1356:1;13\
    57:1;1358:1;1359:;1360:;1360:1;1361:;1362:;1363:;1364:;1364:1;1365:;1366:;1367:;1367:1;136\
    8:;1369:;1370:;1371:;1372:;1372:1;1373:;1374:;1375:;1375:1;1376:;1377:;1378:;1379:;1380:;1\
    380:1;1381:;1382:;1383:;1383:1;1384:;1385:;1386:;1387:;1388:;1389:;1389:1;1390:"
/-- The recorded number of reversed routes for row 020. -/
def RouteRow020Reversals : ℕ := 365375409332725729550935715288906134862127169535

/-- The route validity condition for a column of row 020. -/
abbrev RouteRow020Check (j : Fin 302) : Prop :=
  let route := (RouteRow020[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow020Reversals j.val == 1)
    (20, 0 + j.val) = true

theorem RouteRow020OK : ∀ j : Fin 302, RouteRow020Check j :=
  Scan338345.checkRow (w := 302) RouteRow020 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow020Reversals j == 1)
    (20, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 021. -/
def RouteRow021 : Array (Route 2) := doubleRoutes% "18:;34:10;40:0;102:100;214:;230:10;343:;53\
    6:;359:10;552:10;365:0;558:0;427:100;620:100;724:;788:;908:;804:10;924:10;1026:;1210:;1391\
    :;1392:;1393:;1394:;1395:;1396:;1397:;1398:;1399:;1400:;1401:;1402:;1403:;1404:;1405:;1406\
    :;1407:;1408:;1409:;1410:;1411:;1042:10;1226:10;1412:;1413:;1414:;1415:;1416:;1417:;1418:;\
    1419:;1420:;1421:;1422:;1423:;1424:;1425:;1426:;1427:;1428:;1429:;1430:;1431:;1432:;1433:;\
    1434:;1435:;1436:;1437:;1438:;1439:;1440:;1441:;1442:;1443:;1444:;1445:;1414:0;1446:;1447:\
    \x3b1448:;1048:0;1231:0;1449:;1450:;1451:;1452:;1453:;1454:;1455:;1456:;1457:;1458:;1459:;\
    1460:;1461:;1462:;1463:;1464:;1465:;1466:;1467:;1468:;1469:;1470:;1471:;1472:;1473:;1474:;\
    1475:;1476:;1477:;1478:;1479:;1480:;1481:;1482:;1483:;1484:;1485:;1486:;1487:;1488:;1489:;\
    1490:;1491:;1492:;1493:;1494:;1495:;1496:;1497:;1498:;1499:;1500:;1501:;1502:;1503:;1504:;\
    1505:;1506:;1507:;1508:;1509:;1510:;1511:;1512:;1513:;1514:;1515:;1516:;1517:;1518:;1519:;\
    1520:;1521:;1522:;1110:100;1293:100;1523:;1524:;1525:;1526:;1527:;1528:;1529:;1530:;1531:;\
    1532:;1533:;1534:;1535:;1536:;1537:;1538:;1539:;1540:;1541:;1542:;1543:;1544:;1545:;1546:;\
    1547:;1548:;1549:;1550:;1551:;1552:;1553:;1554:;1555:;1556:;1557:;1558:;1559:;1560:;1561:;\
    1562:;1563:;1564:;1565:;1566:;1567:;1568:;1569:;1570:;1571:;1572:;1573:;1574:;1575:;1576:;\
    1577:;1578:;1579:;1580:;1581:;1582:;1583:;1584:;1585:;1586:;1587:;1588:;1589:;1590:;1591:;\
    1592:;1593:;1594:;1595:;1596:;1597:;1598:;1599:;1600:;1601:;1602:;1603:;1604:;1605:;1606:;\
    1607:;1608:;1609:;1610:;1611:;1612:;1613:;1614:;1615:;1616:;1617:;1618:;1619:;1620:;1621:;\
    1622:;1623:;1624:;1625:;1626:;1627:;1628:;1629:;1630:;1631:;1632:;1633:;1634:;1635:;1636:;\
    1637:;1638:;1639:;1640:;1641:;1642:;1643:;1644:;1645:;1646:;1647:;1648:;1649:;1650:;1651:;\
    1652:;1653:;1654:;1655:;1656:;1657:;1658:;1659:;1660:;1661:;1662:;1663:;1664:"
/-- The recorded number of reversed routes for row 021. -/
def RouteRow021Reversals : ℕ := 1096126227998177188652778433878502557143481188351

/-- The route validity condition for a column of row 021. -/
abbrev RouteRow021Check (j : Fin 302) : Prop :=
  let route := (RouteRow021[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow021Reversals j.val == 1)
    (21, 0 + j.val) = true

theorem RouteRow021OK : ∀ j : Fin 302, RouteRow021Check j :=
  Scan338345.checkRow (w := 302) RouteRow021 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow021Reversals j == 1)
    (21, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 022. -/
def RouteRow022 : Array (Route 2) := doubleRoutes% "19:;35:10;41:0;103:100;215:;231:10;344:;53\
    7:;360:10;553:10;366:0;559:0;428:100;621:100;725:;789:;909:;805:10;925:10;1027:;1211:;1392\
    :;1665:;1394:1;1666:;1667:;1668:;1669:;1670:;1671:;1672:;1673:;1674:;1675:;1676:;1677:;167\
    8:;1679:;1680:;1681:;1411:10;1682:;1043:10;1227:10;1683:;1684:;1446:000;1685:;1686:;1687:;\
    1688:;1689:;1690:;1691:;1692:;1693:;1694:;1695:;1696:;1697:;1698:;1699:;1700:;1701:;1702:;\
    1703:;1704:;1705:;1706:;1707:;1708:;1709:;1710:;1711:;1712:;1713:;1714:;1715:;1415:0;1685:\
    0;1716:;1717:;1049:0;1232:0;1450:01;1718:;1719:;1720:;1721:;1722:;1723:;1724:;1725:;1726:;\
    1727:;1728:;1729:;1730:;1731:;1732:;1733:;1734:;1735:;1736:;1737:;1738:;1739:;1740:;1741:;\
    1742:;1743:;1744:;1745:;1746:;1747:;1748:;1749:;1750:;1751:;1752:;1753:;1754:;1755:;1756:;\
    1757:;1758:;1759:;1760:;1761:;1762:;1763:;1764:;1765:;1766:;1767:;1768:;1769:;1770:;1771:;\
    1772:;1773:;1774:;1775:;1776:;1777:;1778:;1779:;1780:;1781:;1782:;1783:;1784:;1785:;1786:;\
    1520:100;1787:;1522:00;1788:;1111:100;1294:100;1789:;1790:;1791:;1792:;1793:;1794:;1795:;1\
    796:;1797:;1798:;1799:;1800:;1801:;1802:;1803:;1804:;1805:;1806:;1807:;1808:;1809:;1810:;1\
    811:;1812:;1813:;1814:;1815:;1816:;1817:;1818:;1819:;1820:;1821:;1822:;1823:;1824:;1825:;1\
    826:;1827:;1828:;1829:;1830:;1831:;1832:;1833:;1834:;1835:;1836:;1837:;1838:;1839:;1840:;1\
    841:;1842:;1843:;1844:;1845:;1846:;1847:;1848:;1849:;1850:;1851:;1852:;1853:;1854:;1855:;1\
    856:;1857:;1858:;1859:;1860:;1861:;1862:;1863:;1864:;1865:;1866:;1867:;1868:;1869:;1870:;1\
    871:;1872:;1873:;1874:;1875:;1876:;1877:;1878:;1879:;1880:;1881:;1882:;1883:;1884:;1885:;1\
    886:;1887:;1888:;1889:;1890:;1891:;1892:;1893:;1894:;1895:;1896:;1897:;1898:;1899:;1900:;1\
    901:;1902:;1903:;1904:;1905:;1906:;1907:;1908:;1909:;1910:;1911:;1912:;1913:;1914:;1915:;1\
    916:;1917:;1918:;1919:;1920:;1921:;1922:;1923:;1924:;1925:;1926:;1927:;1928:;1929:;1930:"
/-- The recorded number of reversed routes for row 022. -/
def RouteRow022Reversals : ℕ := 1210306043414653979137461258710485880903749861375

/-- The route validity condition for a column of row 022. -/
abbrev RouteRow022Check (j : Fin 302) : Prop :=
  let route := (RouteRow022[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow022Reversals j.val == 1)
    (22, 0 + j.val) = true

theorem RouteRow022OK : ∀ j : Fin 302, RouteRow022Check j :=
  Scan338345.checkRow (w := 302) RouteRow022 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow022Reversals j == 1)
    (22, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 025. -/
def RouteRow025 : Array (Route 2) := doubleRoutes% "20:;38:10;38:0;100:00;216:;234:0;345:;538:\
    \x3b363:10;556:10;363:0;556:0;425:00;618:00;726:;790:;910:;808:0;928:0;1028:;1212:;1395:;1\
    667:;1395:1;1667:1;1931:;1932:;1933:;1934:;1935:;1936:;1937:;1938:;1939:;1939:1;1940:;1941\
    :;1942:;1943:;1944:;1412:10;1683:10;1046:10;1229:10;1945:;1946:;1447:000;1716:000;1947:;19\
    48:;1949:;1950:;1951:;1952:;1953:;1954:;1955:;1956:;1957:;1958:;1959:;1960:;1961:;1962:;19\
    63:;1964:;1965:;1966:;1967:;1968:;1969:;1970:;1971:;1972:;1973:;1974:;1975:;1976:;1412:0;1\
    683:0;1945:0;1946:1;1046:0;1229:0;1447:01;1716:01;1947:1;1948:1;1949:1;1950:1;1951:1;1952:\
    1;1954:1;1953:1;1955:1;1956:1;1957:1;1958:1;1959:1;1960:1;1962:1;1961:1;1963:1;1964:1;1965\
    :1;1966:1;1967:1;1968:1;1970:1;1969:1;1971:1;1972:1;1973:1;1974:1;1975:1;1976:1;1977:;1978\
    :;1978:1;1979:;1980:;1981:;1982:;1982:1;1983:;1984:;1984:1;1985:;1986:;1987:;1988:;1989:;1\
    989:1;1990:;1991:;1991:1;1992:;1993:;1994:;1995:;1996:;1996:1;1997:;1998:;1998:1;1999:;200\
    0:;2001:;2002:;2003:;2004:;2004:1;2005:;2006:;1517:100;1785:100;1517:00;1785:00;1108:00;12\
    91:00;2007:;2008:;2009:;2010:;2011:;2012:;2013:;2013:1;2014:;2015:;2016:;2017:;2018:;2019:\
    \x3b2020:;2020:1;2021:;2022:;2023:;2024:;2025:;2026:;2027:;2027:1;2028:;2029:;2030:;2031:;\
    2032:;2033:;2034:;2035:;2036:;2037:;2038:;2039:;2040:;2041:;2042:;2043:;2044:;2045:;2046:;\
    2047:;2048:;2049:;2050:;2051:;2052:;2053:;2054:;2055:;2056:;2057:;2058:;2059:;2060:;2061:;\
    2062:;2063:;2064:;2065:;2066:;2067:;2068:;2069:;2034:1;2036:1;2035:1;2037:1;2038:1;2039:1;\
    2040:1;2041:1;2042:1;2044:1;2043:1;2045:1;2046:1;2047:1;2048:1;2049:1;2050:1;2051:1;2053:1\
    \x3b2052:1;2054:1;2055:1;2056:1;2057:1;2058:1;2059:1;2060:1;2062:1;2061:1;2063:1;2064:1;20\
    65:1;2066:1;2067:1;2068:1;2069:1;2070:;2071:;2071:1;2072:;2073:;2074:;2075:;2075:1;2076:;2\
    077:;2078:;2078:1;2079:;2080:;2081:;2082:;2083:;2083:1;2084:;2085:;2086:;2086:1;2087:;2088\
    :;2089:;2090:;2091:;2091:1;2092:;2093:;2094:;2094:1;2095:;2096:;2097:;2098:;2099:;2100:;21\
    00:1;2101:"
/-- The recorded number of reversed routes for row 025. -/
def RouteRow025Reversals : ℕ := 1438665674247607560106826908374452528424287207423

/-- The route validity condition for a column of row 025. -/
abbrev RouteRow025Check (j : Fin 302) : Prop :=
  let route := (RouteRow025[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow025Reversals j.val == 1)
    (25, 0 + j.val) = true

theorem RouteRow025OK : ∀ j : Fin 302, RouteRow025Check j :=
  Scan338345.checkRow (w := 302) RouteRow025 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow025Reversals j == 1)
    (25, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 026. -/
def RouteRow026 : Array (Route 2) := doubleRoutes% "21:;39:10;39:0;101:00;217:;235:0;346:;539:\
    \x3b364:10;557:10;364:0;557:0;426:00;619:00;727:;791:;911:;809:0;929:0;1029:;1213:;1396:;1\
    668:;1396:1;1668:1;1932:;2102:;2103:;2104:;2105:;2106:;2107:;2108:;2109:;2109:1;2110:;2111\
    :;2112:;2113:;2114:;1413:10;1684:10;1047:10;1230:10;1946:10;2115:;1448:000;1717:000;2116:;\
    2117:;2118:;2119:;2120:;2121:;2122:;2123:;2124:;2125:;2126:;2127:;2128:;2129:;2130:;2131:;\
    2132:;2133:;2134:;2135:;2136:;2137:;2138:;2139:;2140:;2141:;2142:;2143:;2144:;2145:;1413:0\
    \x3b1684:0;1946:0;2115:0;1047:0;1230:0;1448:01;1717:01;2116:1;2117:1;2118:1;2119:1;2120:1;\
    2121:1;2123:1;2122:1;2124:1;2125:1;2126:1;2127:1;2128:1;2129:1;2131:1;2130:1;2132:1;2133:1\
    \x3b2134:1;2135:1;2136:1;2137:1;2139:1;2138:1;2140:1;2141:1;2142:1;2143:1;2144:1;2145:1;21\
    46:;2147:;2147:1;2148:;2149:;2150:;2151:;2151:1;2152:;2153:;2153:1;2154:;2155:;2156:;2157:\
    \x3b2158:;2158:1;2159:;2160:;2160:1;2161:;2162:;2163:;2164:;2165:;2165:1;2166:;2167:;2167:\
    1;2168:;2169:;2170:;2171:;2172:;2173:;2173:1;2006:00;2174:;1518:100;1786:100;1518:00;1786:\
    00;1109:00;1292:00;2175:;2176:;2177:;2178:;2179:;2180:;2181:;2181:1;2182:;2183:;2184:;2185\
    :;2186:;2187:;2188:;2188:1;2189:;2190:;2191:;2192:;2193:;2194:;2195:;2195:1;2196:;2197:;21\
    98:;2199:;2200:;2201:;2202:;2203:;2204:;2205:;2206:;2207:;2208:;2209:;2210:;2211:;2212:;22\
    13:;2214:;2215:;2216:;2217:;2218:;2219:;2220:;2221:;2222:;2223:;2224:;2225:;2226:;2227:;22\
    28:;2229:;2230:;2231:;2232:;2233:;2234:;2235:;2236:;2237:;2202:1;2204:1;2203:1;2205:1;2206\
    :1;2207:1;2208:1;2209:1;2210:1;2212:1;2211:1;2213:1;2214:1;2215:1;2216:1;2217:1;2218:1;221\
    9:1;2221:1;2220:1;2222:1;2223:1;2224:1;2225:1;2226:1;2227:1;2228:1;2230:1;2229:1;2231:1;22\
    32:1;2233:1;2234:1;2235:1;2236:1;2237:1;2238:;2239:;2239:1;2240:;2241:;2242:;2243:;2243:1;\
    2244:;2245:;2246:;2246:1;2247:;2248:;2249:;2250:;2251:;2251:1;2252:;2253:;2254:;2254:1;225\
    5:;2256:;2257:;2258:;2259:;2259:1;2260:;2261:;2262:;2262:1;2263:;2264:;2265:;2266:;2267:;2\
    268:;2268:1;2269:"
/-- The recorded number of reversed routes for row 026. -/
def RouteRow026Reversals : ℕ := 1444374665018431399631062470103889755820387205119

/-- The route validity condition for a column of row 026. -/
abbrev RouteRow026Check (j : Fin 302) : Prop :=
  let route := (RouteRow026[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow026Reversals j.val == 1)
    (26, 0 + j.val) = true

theorem RouteRow026OK : ∀ j : Fin 302, RouteRow026Check j :=
  Scan338345.checkRow (w := 302) RouteRow026 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow026Reversals j == 1)
    (26, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 027. -/
def RouteRow027 : Array (Route 2) := doubleRoutes% "22:;44:10;44:0;106:00;218:;238:0;347:;540:\
    \x3b369:10;562:10;369:0;562:0;431:00;624:00;728:;792:;912:;812:0;932:0;1030:;1214:;1397:;1\
    669:;1397:1;1669:1;1933:;2103:;2270:;2271:;2272:;2273:;2274:;2275:;2276:;2276:1;2277:;2278\
    :;2279:;2280:;2281:;1418:10;1688:10;1052:10;1235:10;1949:10;2118:10;1453:000;1721:000;2282\
    :;2283:;2284:;2285:;2286:;2287:;2288:;2289:;2290:;2291:;2292:;2293:;2294:;2295:;2296:;2297\
    :;2298:;2299:;2300:;2301:;2302:;2303:;2304:;2305:;2306:;2307:;2308:;2309:;2310:;2311:;1418\
    :0;1688:0;1949:0;2118:0;1052:0;1235:0;1453:01;1721:01;2282:1;2283:1;2284:0;2285:1;2286:1;2\
    287:1;2289:1;2288:1;2290:1;2291:1;2292:1;2293:1;2294:1;2295:1;2297:1;2296:1;2298:1;2299:1;\
    2300:1;2301:1;2302:1;2303:1;2305:1;2304:1;2306:1;2307:1;2308:1;2309:1;2310:1;2311:1;2312:;\
    2313:;2313:1;2314:;2315:;2316:;2317:;2317:1;2318:;2319:;2319:1;2320:;2321:;2322:;2323:;232\
    4:;2324:1;2325:;2326:;2326:1;2327:;2328:;2329:;2330:;2331:;2331:1;2332:;2333:;2333:1;2334:\
    \x3b2335:;2336:;2337:;2338:;2339:;2339:1;2007:00;2175:00;1523:100;1789:100;1523:00;1789:00\
    \x3b1114:00;1296:00;2340:;2341:;2342:;2343:;2344:;2345:;2346:;2346:1;2347:;2348:;2349:;235\
    0:;2351:;2352:;2353:;2353:1;2354:;2355:;2356:;2357:;2358:;2359:;2360:;2360:1;2361:;2362:;2\
    363:;2364:;2365:;2366:;2367:;2368:;2369:;2370:;2371:;2372:;2373:;2374:;2375:;2376:;2377:;2\
    378:;2379:;2380:;2381:;2382:;2383:;2384:;2385:;2386:;2387:;2388:;2389:;2390:;2391:;2392:;2\
    393:;2394:;2395:;2396:;2397:;2398:;2399:;2400:;2401:;2402:;2367:1;2369:1;2368:1;2370:1;237\
    1:1;2372:1;2373:1;2374:1;2375:1;2377:1;2376:1;2378:1;2379:1;2380:1;2381:1;2382:1;2383:1;23\
    84:1;2386:1;2385:1;2387:1;2388:1;2389:1;2390:1;2391:1;2392:1;2393:1;2395:1;2394:1;2396:1;2\
    397:1;2398:1;2399:1;2400:1;2401:1;2402:1;2403:;2404:;2404:1;2405:;2406:;2407:;2408:;2408:1\
    \x3b2409:;2410:;2411:;2411:1;2412:;2413:;2414:;2415:;2416:;2416:1;2417:;2418:;2419:;2419:1\
    \x3b2420:;2421:;2422:;2423:;2424:;2424:1;2425:;2426:;2427:;2427:1;2428:;2429:;2430:;2431:;\
    2432:;2433:;2433:1;2434:"
/-- The recorded number of reversed routes for row 027. -/
def RouteRow027Reversals : ℕ := 1455792646560079078679838242869307097164613156863

/-- The route validity condition for a column of row 027. -/
abbrev RouteRow027Check (j : Fin 302) : Prop :=
  let route := (RouteRow027[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow027Reversals j.val == 1)
    (27, 0 + j.val) = true

theorem RouteRow027OK : ∀ j : Fin 302, RouteRow027Check j :=
  Scan338345.checkRow (w := 302) RouteRow027 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow027Reversals j == 1)
    (27, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 028. -/
def RouteRow028 : Array (Route 2) := doubleRoutes% "23:;45:10;45:0;107:00;219:;239:0;348:;541:\
    \x3b370:10;563:10;370:0;563:0;432:00;625:00;729:;793:;913:;813:0;933:0;1031:;1215:;1398:;1\
    670:;1398:1;1670:1;1934:;2104:;2271:;2435:;2436:;2437:;2438:;2439:;2440:;2440:1;2441:;2442\
    :;2443:;2444:;2445:;1419:10;1689:10;1053:10;1236:10;1950:10;2119:10;1454:000;1722:000;2446\
    :;2447:;2285:10;2448:;2449:;2450:;2451:;2452:;2453:;2454:;2455:;2456:;2457:;2458:;2459:;24\
    60:;2461:;2462:;2463:;2464:;2465:;2466:;2467:;2468:;2469:;2470:;2471:;2472:;2473:;2474:;14\
    19:0;1689:0;1950:0;2119:0;1053:0;1236:0;1454:01;1722:01;2446:1;2447:1;2285:0;2448:0;2449:1\
    \x3b2450:1;2452:1;2451:1;2453:1;2454:1;2455:1;2456:1;2457:1;2458:1;2460:1;2459:1;2461:1;24\
    62:1;2463:1;2464:1;2465:1;2466:1;2468:1;2467:1;2469:1;2470:1;2471:1;2472:1;2473:1;2474:1;2\
    475:;2476:;2476:1;2477:;2478:;2479:;2480:;2480:1;2481:;2482:;2482:1;2483:;2484:;2485:;2486\
    :;2487:;2487:1;2488:;2489:;2489:1;2490:;2491:;2492:;2493:;2494:;2494:1;2495:;2496:;2496:1;\
    2497:;2498:;2499:;2500:;2501:;2502:;2502:1;2008:00;2176:00;1524:100;1790:100;1524:00;1790:\
    00;1115:00;1297:00;2341:00;2503:;2504:;2505:;2506:;2507:;2508:;2508:1;2509:;2510:;2511:;25\
    12:;2513:;2514:;2515:;2515:1;2516:;2517:;2518:;2519:;2520:;2521:;2522:;2522:1;2523:;2524:;\
    2525:;2526:;2527:;2528:;2529:;2530:;2531:;2532:;2533:;2534:;2535:;2536:;2537:;2538:;2539:;\
    2540:;2541:;2542:;2543:;2544:;2545:;2546:;2547:;2548:;2549:;2550:;2551:;2552:;2553:;2554:;\
    2555:;2556:;2557:;2558:;2559:;2560:;2561:;2562:;2563:;2564:;2529:1;2531:1;2530:1;2532:1;25\
    33:1;2534:1;2535:1;2536:1;2537:1;2539:1;2538:1;2540:1;2541:1;2542:1;2543:1;2544:1;2545:1;2\
    546:1;2548:1;2547:1;2549:1;2550:1;2551:1;2552:1;2553:1;2554:1;2555:1;2557:1;2556:1;2558:1;\
    2559:1;2560:1;2561:1;2562:1;2563:1;2564:1;2565:;2566:;2566:1;2567:;2568:;2569:;2570:;2570:\
    1;2571:;2572:;2573:;2573:1;2574:;2575:;2576:;2577:;2578:;2578:1;2579:;2580:;2581:;2581:1;2\
    582:;2583:;2584:;2585:;2586:;2586:1;2587:;2588:;2589:;2589:1;2590:;2591:;2592:;2593:;2594:\
    \x3b2595:;2595:1;2596:"
/-- The recorded number of reversed routes for row 028. -/
def RouteRow028Reversals : ℕ := 2917294283890981996884142045605233932858036322303

/-- The route validity condition for a column of row 028. -/
abbrev RouteRow028Check (j : Fin 302) : Prop :=
  let route := (RouteRow028[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow028Reversals j.val == 1)
    (28, 0 + j.val) = true

theorem RouteRow028OK : ∀ j : Fin 302, RouteRow028Check j :=
  Scan338345.checkRow (w := 302) RouteRow028 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow028Reversals j == 1)
    (28, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 029. -/
def RouteRow029 : Array (Route 2) := doubleRoutes% "24:;46:10;46:0;110:00;220:;240:0;349:;542:\
    \x3b371:10;564:10;371:0;564:0;435:00;628:00;730:;794:;914:;814:0;934:0;1032:;1216:;1399:;1\
    671:;1399:1;1671:1;1935:;2105:;2272:;2436:;2597:;2598:;2599:;2600:;2601:;2601:1;2602:;2603\
    :;2604:;2605:;2606:;1420:10;1690:10;1054:10;1237:10;1951:10;2120:10;1455:000;1723:000;2607\
    :;2608:;2286:10;2449:10;2609:;2610:;2611:;2612:;2613:;2614:;2615:;2616:;2617:;2618:;2619:;\
    2620:;2621:;2622:;2623:;2624:;2625:;2626:;2627:;2628:;2629:;2630:;2631:;2632:;2633:;2634:;\
    1420:0;1690:0;1951:0;2120:0;1054:0;1237:0;1455:01;1723:01;2607:1;2608:1;2286:0;2449:0;2609\
    :0;2610:1;2612:1;2611:1;2613:1;2614:1;2615:1;2616:1;2617:1;2618:1;2620:1;2619:1;2621:1;262\
    2:1;2623:1;2624:1;2625:1;2626:1;2628:1;2627:1;2629:1;2630:1;2631:1;2632:1;2633:1;2634:1;26\
    35:;2636:;2636:1;2637:;2638:;2639:;2640:;2640:1;2641:;2642:;2642:1;2643:;2644:;2645:;2646:\
    \x3b2647:;2647:1;2648:;2649:;2649:1;2650:;2651:;2652:;2653:;2654:;2654:1;2655:;2656:;2656:\
    1;2657:;2658:;2659:;2660:;2661:;2662:;2662:1;2011:00;2179:00;1527:100;1793:100;1527:00;179\
    3:00;1118:00;1300:00;2344:00;2506:00;2663:;2664:;2665:;2666:;2667:;2667:1;2668:;2669:;2670\
    :;2671:;2672:;2673:;2674:;2674:1;2675:;2676:;2677:;2678:;2679:;2680:;2681:;2681:1;2682:;26\
    83:;2684:;2685:;2686:;2687:;2688:;2689:;2690:;2691:;2692:;2693:;2694:;2695:;2696:;2697:;26\
    98:;2699:;2700:;2701:;2702:;2703:;2704:;2705:;2706:;2707:;2708:;2709:;2710:;2711:;2712:;27\
    13:;2714:;2715:;2716:;2717:;2718:;2719:;2720:;2721:;2722:;2723:;2688:1;2690:1;2689:1;2691:\
    1;2692:1;2693:1;2694:1;2695:1;2696:1;2698:1;2697:1;2699:1;2700:1;2701:1;2702:1;2703:1;2704\
    :1;2705:1;2707:1;2706:1;2708:1;2709:1;2710:1;2711:1;2712:1;2713:1;2714:1;2716:1;2715:1;271\
    7:1;2718:1;2719:1;2720:1;2721:1;2722:1;2723:1;2724:;2725:;2725:1;2726:;2727:;2728:;2729:;2\
    729:1;2730:;2731:;2732:;2732:1;2733:;2734:;2735:;2736:;2737:;2737:1;2738:;2739:;2740:;2740\
    :1;2741:;2742:;2743:;2744:;2745:;2745:1;2746:;2747:;2748:;2748:1;2749:;2750:;2751:;2752:;2\
    753:;2754:;2754:1;2755:"
/-- The recorded number of reversed routes for row 029. -/
def RouteRow029Reversals : ℕ := 5840297558552787833292749651077087604244882653183

/-- The route validity condition for a column of row 029. -/
abbrev RouteRow029Check (j : Fin 302) : Prop :=
  let route := (RouteRow029[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow029Reversals j.val == 1)
    (29, 0 + j.val) = true

theorem RouteRow029OK : ∀ j : Fin 302, RouteRow029Check j :=
  Scan338345.checkRow (w := 302) RouteRow029 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow029Reversals j == 1)
    (29, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 030. -/
def RouteRow030 : Array (Route 2) := doubleRoutes% "25:;42:10;42:0;108:00;221:;236:0;350:;543:\
    \x3b367:10;560:10;367:0;560:0;433:00;626:00;731:;795:;915:;810:0;930:0;1033:;1217:;1400:;1\
    672:;1400:1;1672:1;1936:;2106:;2273:;2437:;2598:;2756:;2757:;2758:;2759:;2759:1;2760:;2761\
    :;2762:;2763:;2764:;1416:10;1686:10;1050:10;1233:10;1947:10;2116:10;1451:000;1719:000;2765\
    :;2766:;2282:10;2446:10;2607:10;2767:;2768:;2769:;2770:;2771:;2772:;2773:;2774:;2775:;2776\
    :;2777:;2778:;2779:;2780:;2781:;2782:;2783:;2784:;2785:;2786:;2787:;2788:;2789:;2790:;2791\
    :;1416:0;1686:0;1947:0;2116:0;1050:0;1233:0;1451:01;1719:01;2765:0;2766:1;2282:0;2446:0;26\
    07:0;2767:1;2769:1;2768:1;2770:1;2771:1;2772:1;2773:1;2774:1;2775:1;2777:1;2776:1;2778:1;2\
    779:1;2780:1;2781:1;2782:1;2783:1;2785:1;2784:1;2786:1;2787:1;2788:1;2789:1;2790:1;2791:1;\
    2792:;2793:;2793:1;2794:;2795:;2796:;2797:;2797:1;2798:;2799:;2799:1;2800:;2801:;2802:;280\
    3:;2804:;2804:1;2805:;2806:;2806:1;2807:;2808:;2809:;2810:;2811:;2811:1;2812:;2813:;2813:1\
    \x3b2814:;2815:;2816:;2817:;2818:;2819:;2819:1;2009:00;2177:00;1525:100;1791:100;1525:00;1\
    791:00;1116:00;1298:00;2342:00;2504:00;2820:;2821:;2663:00;2822:;2823:;2823:1;2824:;2825:;\
    2826:;2827:;2828:;2829:;2830:;2830:1;2831:;2832:;2833:;2834:;2835:;2836:;2837:;2837:1;2838\
    :;2839:;2840:;2841:;2842:;2843:;2844:;2845:;2846:;2847:;2848:;2849:;2850:;2851:;2852:;2853\
    :;2854:;2855:;2856:;2857:;2858:;2859:;2860:;2861:;2862:;2863:;2864:;2865:;2866:;2867:;2868\
    :;2869:;2870:;2871:;2872:;2873:;2874:;2875:;2876:;2877:;2878:;2879:;2844:1;2846:1;2845:1;2\
    847:1;2848:1;2849:1;2850:1;2851:1;2852:1;2854:1;2853:1;2855:1;2856:1;2857:1;2858:1;2859:1;\
    2860:1;2861:1;2863:1;2862:1;2864:1;2865:1;2866:1;2867:1;2868:1;2869:1;2870:1;2872:1;2871:1\
    \x3b2873:1;2874:1;2875:1;2876:1;2877:1;2878:1;2879:1;2880:;2881:;2881:1;2882:;2883:;2884:;\
    2885:;2885:1;2886:;2887:;2888:;2888:1;2889:;2890:;2891:;2892:;2893:;2893:1;2894:;2895:;289\
    6:;2896:1;2897:;2898:;2899:;2900:;2901:;2901:1;2902:;2903:;2904:;2904:1;2905:;2906:;2907:;\
    2908:;2909:;2910:;2910:1;2911:"
/-- The recorded number of reversed routes for row 030. -/
def RouteRow030Reversals : ℕ := 29224323755847234524551784345790075758607148777471

/-- The route validity condition for a column of row 030. -/
abbrev RouteRow030Check (j : Fin 302) : Prop :=
  let route := (RouteRow030[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow030Reversals j.val == 1)
    (30, 0 + j.val) = true

theorem RouteRow030OK : ∀ j : Fin 302, RouteRow030Check j :=
  Scan338345.checkRow (w := 302) RouteRow030 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow030Reversals j == 1)
    (30, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 031. -/
def RouteRow031 : Array (Route 2) := doubleRoutes% "26:;43:10;43:0;109:00;222:;237:0;351:;544:\
    \x3b368:10;561:10;368:0;561:0;434:00;627:00;732:;796:;916:;811:0;931:0;1034:;1218:;1401:;1\
    673:;1401:1;1673:1;1937:;2107:;2274:;2438:;2599:;2757:;2912:;2913:;2914:;2914:1;2915:;2916\
    :;2917:;2918:;2919:;1417:10;1687:10;1051:10;1234:10;1948:10;2117:10;1452:000;1720:000;2766\
    :10;2920:;2283:10;2447:10;2608:10;2921:;2922:;2923:;2924:;2925:;2926:;2927:;2928:;2929:;29\
    30:;2931:;2932:;2933:;2934:;2935:;2936:;2937:;2938:;2939:;2940:;2941:;2942:;2943:;2944:;29\
    45:;1417:0;1687:0;1948:0;2117:0;1051:0;1234:0;1452:01;1720:01;2766:0;2920:0;2283:0;2447:0;\
    2608:0;2921:1;2923:1;2922:1;2924:1;2925:1;2926:1;2927:1;2928:1;2929:1;2931:1;2930:1;2932:1\
    \x3b2933:1;2934:1;2935:1;2936:1;2937:1;2939:1;2938:1;2940:1;2941:1;2942:1;2943:1;2944:1;29\
    45:1;2946:;2947:;2947:1;2948:;2949:;2950:;2951:;2951:1;2952:;2953:;2953:1;2954:;2955:;2956\
    :;2957:;2958:;2958:1;2959:;2960:;2960:1;2961:;2962:;2963:;2964:;2965:;2965:1;2966:;2967:;2\
    967:1;2968:;2969:;2970:;2971:;2972:;2973:;2973:1;2010:00;2178:00;1526:100;1792:100;1526:00\
    \x3b1792:00;1117:00;1299:00;2343:00;2505:00;2821:00;2974:;2664:00;2975:;2976:;2976:1;2977:\
    \x3b2978:;2979:;2980:;2981:;2982:;2983:;2983:1;2984:;2985:;2986:;2987:;2988:;2989:;2990:;2\
    990:1;2991:;2992:;2993:;2994:;2995:;2996:;2997:;2998:;2999:;3000:;3001:;3002:;3003:;3004:;\
    3005:;3006:;3007:;3008:;3009:;3010:;3011:;3012:;3013:;3014:;3015:;3016:;3017:;3018:;3019:;\
    3020:;3021:;3022:;3023:;3024:;3025:;3026:;3027:;3028:;3029:;3030:;3031:;3032:;2997:1;2999:\
    1;2998:1;3000:1;3001:1;3002:1;3003:1;3004:1;3005:1;3007:1;3006:1;3008:1;3009:1;3010:1;3011\
    :1;3012:1;3013:1;3014:1;3016:1;3015:1;3017:1;3018:1;3019:1;3020:1;3021:1;3022:1;3023:1;302\
    5:1;3024:1;3026:1;3027:1;3028:1;3029:1;3030:1;3031:1;3032:1;3033:;3034:;3034:1;3035:;3036:\
    \x3b3037:;3038:;3038:1;3039:;3040:;3041:;3041:1;3042:;3043:;3044:;3045:;3046:;3046:1;3047:\
    \x3b3048:;3049:;3049:1;3050:;3051:;3052:;3053:;3054:;3054:1;3055:;3056:;3057:;3057:1;3058:\
    \x3b3059:;3060:;3061:;3062:;3063:;3063:1;3064:"
/-- The recorded number of reversed routes for row 031. -/
def RouteRow031Reversals : ℕ := 35070330305170846197366678419160118791241291792383

/-- The route validity condition for a column of row 031. -/
abbrev RouteRow031Check (j : Fin 302) : Prop :=
  let route := (RouteRow031[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow031Reversals j.val == 1)
    (31, 0 + j.val) = true

theorem RouteRow031OK : ∀ j : Fin 302, RouteRow031Check j :=
  Scan338345.checkRow (w := 302) RouteRow031 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow031Reversals j == 1)
    (31, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 2) := doubleRoutes% "27:;48:10;48:0;113:00;223:;242:0;352:;545:\
    \x3b373:10;566:10;373:0;566:0;438:00;631:00;733:;797:;917:;816:0;936:0;1035:;1219:;1402:;1\
    674:;1402:1;1674:1;1938:;2108:;2275:;2439:;2600:;2758:;2913:;3065:;3066:;3066:1;3067:;3068\
    :;3069:;3070:;3071:;1422:10;1692:10;1056:10;1239:10;1953:10;2122:10;1458:000;1726:000;2768\
    :10;2922:10;2288:10;2451:10;2611:10;3072:;3073:;3074:;3075:;3076:;3077:;3078:;3079:;3080:;\
    3081:;3082:;3083:;3084:;3085:;3086:;3087:;3088:;3089:;3090:;3091:;3092:;3093:;3094:;3095:;\
    3096:;1422:0;1692:0;1953:0;2122:0;1056:0;1239:0;1458:01;1726:01;2768:0;2922:0;2288:0;2451:\
    0;2611:0;3072:1;3074:1;3073:0;3075:1;3076:1;3077:1;3078:1;3079:1;3080:1;3082:1;3081:1;3083\
    :1;3084:1;3085:1;3086:1;3087:1;3088:1;3090:1;3089:1;3091:1;3092:1;3093:1;3094:1;3095:1;309\
    6:1;3097:;3098:;3098:1;3099:;3100:;3101:;3102:;3102:1;3103:;3104:;3104:1;3105:;3106:;3107:\
    \x3b3108:;3109:;3109:1;3110:;3111:;3111:1;3112:;3113:;3114:;3115:;3116:;3116:1;3117:;3118:\
    \x3b3118:1;3119:;3120:;3121:;3122:;3123:;3124:;3124:1;2014:00;2182:00;1531:100;1797:100;15\
    31:00;1797:00;1121:00;1303:00;2347:00;2509:00;2824:00;2977:00;2668:00;3125:;3126:;3126:1;3\
    127:;3128:;3129:;3130:;3131:;3132:;3133:;3133:1;3134:;3135:;3136:;3137:;3138:;3139:;3140:;\
    3140:1;3141:;3142:;3143:;3144:;3145:;3146:;3147:;3148:;3149:;3150:;3151:;3152:;3153:;3154:\
    \x3b3155:;3156:;3157:;3158:;3159:;3160:;3161:;3162:;3163:;3164:;3165:;3166:;3167:;3168:;31\
    69:;3170:;3171:;3172:;3173:;3174:;3175:;3176:;3177:;3178:;3179:;3180:;3181:;3182:;3147:1;3\
    149:1;3148:1;3150:1;3151:1;3152:1;3153:1;3154:1;3155:1;3157:1;3156:1;3158:1;3159:1;3160:1;\
    3161:1;3162:1;3163:1;3164:1;3166:1;3165:1;3167:1;3168:1;3169:1;3170:1;3171:1;3172:1;3173:1\
    \x3b3175:1;3174:1;3176:1;3177:1;3178:1;3179:1;3180:1;3181:1;3182:1;3183:;3184:;3184:1;3185\
    :;3186:;3187:;3188:;3188:1;3189:;3190:;3191:;3191:1;3192:;3193:;3194:;3195:;3196:;3196:1;3\
    197:;3198:;3199:;3199:1;3200:;3201:;3202:;3203:;3204:;3204:1;3205:;3206:;3207:;3207:1;3208\
    :;3209:;3210:;3211:;3212:;3213:;3213:1;3214:"
/-- The recorded number of reversed routes for row 032. -/
def RouteRow032Reversals : ℕ := 46762343403818069543006060601204666553640046034943

/-- The route validity condition for a column of row 032. -/
abbrev RouteRow032Check (j : Fin 302) : Prop :=
  let route := (RouteRow032[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow032Reversals j.val == 1)
    (32, 0 + j.val) = true

theorem RouteRow032OK : ∀ j : Fin 302, RouteRow032Check j :=
  Scan338345.checkRow (w := 302) RouteRow032 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow032Reversals j == 1)
    (32, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 033. -/
def RouteRow033 : Array (Route 2) := doubleRoutes% "28:;47:10;50:0;112:100;224:;241:10;353:;54\
    6:;372:10;565:10;375:0;568:0;437:100;630:100;734:;798:;918:;815:10;935:10;1036:;1220:;1403\
    :;1675:;1404:1;1676:1;1939:;2109:;2276:;2440:;2601:;2759:;2914:;3066:;3215:;3216:;3217:;32\
    18:;3219:;3220:;3221:;1421:10;1691:10;1055:10;1238:10;1952:10;2121:10;1456:000;1724:000;27\
    67:10;2921:10;2287:10;2450:10;2610:10;3222:;3072:10;3223:;3224:;3225:;3226:;3227:;3228:;32\
    29:;3230:;3231:;3232:;3233:;3234:;3235:;3236:;3237:;3238:;3239:;3240:;3241:;3242:;3243:;32\
    44:;3245:;1424:0;1694:0;1955:0;2124:0;1058:0;1241:0;1459:01;1727:01;2770:0;2924:0;2290:0;2\
    453:0;2613:0;3224:0;3246:;3075:0;3247:;3248:;3249:;3250:;3251:;3252:;3253:;3254:;3255:;325\
    6:;3257:;3258:;3259:;3260:;3261:;3262:;3263:;3264:;3265:;3266:;3267:;3268:;3269:;3270:;327\
    1:;3272:;3273:;3274:;3275:;3276:;3277:;3278:;3279:;3280:;3281:;3282:;3283:;3284:;3285:;328\
    6:;3287:;3288:;3289:;3290:;3291:;3292:;3293:;3294:;3295:;3296:;3297:;3298:;3299:;3300:;330\
    1:;3302:;3303:;3304:;2013:100;2181:100;1529:100;1795:100;1530:00;1796:00;1120:100;1302:100\
    \x3b2346:100;2508:100;2823:100;2976:100;2667:100;3305:;3306:;3307:;3126:100;3308:;3309:;33\
    10:;3311:;3312:;3313:;3314:;3315:;3316:;3317:;3318:;3319:;3320:;3321:;3322:;3323:;3324:;33\
    25:;3326:;3327:;3328:;3329:;3330:;3331:;3332:;3333:;3334:;3335:;3336:;3337:;3338:;3339:;33\
    40:;3341:;3342:;3343:;3344:;3345:;3346:;3347:;3348:;3349:;3350:;3351:;3352:;3353:;3354:;33\
    55:;3356:;3357:;3358:;3359:;3360:;3361:;3362:;3363:;3364:;3365:;3366:;3367:;3368:;3369:;33\
    70:;3371:;3372:;3373:;3374:;3375:;3376:;3377:;3378:;3379:;3380:;3381:;3382:;3383:;3384:;33\
    85:;3386:;3387:;3388:;3389:;3390:;3391:;3392:;3393:;3394:;3395:;3396:;3397:;3398:;3399:;34\
    00:;3401:;3402:;3403:;3404:;3405:;3406:;3407:;3408:;3409:;3410:;3411:;3412:;3413:;3414:;34\
    15:;3416:;3417:;3418:;3419:;3420:;3421:;3422:;3423:;3424:;3425:;3426:;3427:;3428:;3429:;34\
    30:;3431:;3432:;3433:;3434:;3435:;3436:;3437:;3438:;3439:;3440:"
/-- The recorded number of reversed routes for row 033. -/
def RouteRow033Reversals : ℕ := 420906762560529216603151853656651708360511379734527

/-- The route validity condition for a column of row 033. -/
abbrev RouteRow033Check (j : Fin 302) : Prop :=
  let route := (RouteRow033[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow033Reversals j.val == 1)
    (33, 0 + j.val) = true

theorem RouteRow033OK : ∀ j : Fin 302, RouteRow033Check j :=
  Scan338345.checkRow (w := 302) RouteRow033 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow033Reversals j == 1)
    (33, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 035. -/
def RouteRow035 : Array (Route 2) := doubleRoutes% "29:;49:10;49:0;111:00;225:;243:0;354:;547:\
    \x3b374:10;567:10;374:0;567:0;436:00;629:00;735:;799:;919:;817:0;937:0;1037:;1221:;1405:;1\
    677:;1405:1;1677:1;1940:;2110:;2277:;2441:;2602:;2760:;2915:;3067:;3217:;3217:1;3441:;3442\
    :;3443:;3444:;3445:;1423:10;1693:10;1057:10;1240:10;1954:10;2123:10;1457:000;1725:000;2769\
    :10;2923:10;2289:10;2452:10;2612:10;3223:10;3074:10;3446:;3246:000;3447:;3448:;3449:;3450:\
    \x3b3451:;3452:;3453:;3454:;3455:;3456:;3457:;3458:;3459:;3460:;3461:;3462:;3463:;3464:;34\
    65:;3466:;3467:;1423:0;1693:0;1954:0;2123:0;1057:0;1240:0;1457:01;1725:01;2769:0;2923:0;22\
    89:0;2452:0;2612:0;3223:0;3446:0;3074:0;3246:01;3447:1;3448:1;3449:1;3450:1;3451:1;3453:1;\
    3452:1;3454:1;3455:1;3456:1;3457:1;3458:1;3459:1;3461:1;3460:1;3462:1;3463:1;3464:1;3465:1\
    \x3b3466:1;3467:1;3468:;3469:;3469:1;3470:;3471:;3472:;3473:;3473:1;3474:;3475:;3475:1;347\
    6:;3477:;3478:;3479:;3480:;3480:1;3481:;3482:;3482:1;3483:;3484:;3485:;3486:;3487:;3487:1;\
    3488:;3489:;3489:1;3490:;3491:;3492:;3493:;3494:;3495:;3495:1;2012:00;2180:00;1528:100;179\
    4:100;1528:00;1794:00;1119:00;1301:00;2345:00;2507:00;2822:00;2975:00;2666:00;3496:;3305:1\
    00;3305:00;3125:00;3497:;3498:;3499:;3500:;3501:;3502:;3502:1;3503:;3504:;3505:;3506:;3507\
    :;3508:;3509:;3509:1;3510:;3511:;3512:;3513:;3514:;3515:;3516:;3517:;3518:;3519:;3520:;352\
    1:;3522:;3523:;3524:;3525:;3526:;3527:;3528:;3529:;3530:;3531:;3532:;3533:;3534:;3535:;353\
    6:;3537:;3538:;3539:;3540:;3541:;3542:;3543:;3544:;3545:;3546:;3547:;3548:;3549:;3550:;355\
    1:;3516:1;3518:1;3517:1;3519:1;3520:1;3521:1;3522:1;3523:1;3524:1;3526:1;3525:1;3527:1;352\
    8:1;3529:1;3530:1;3531:1;3532:1;3533:1;3535:1;3534:1;3536:1;3537:1;3538:1;3539:1;3540:1;35\
    41:1;3542:1;3544:1;3543:1;3545:1;3546:1;3547:1;3548:1;3549:1;3550:1;3551:1;3552:;3553:;355\
    3:1;3554:;3555:;3556:;3557:;3557:1;3558:;3559:;3560:;3560:1;3561:;3562:;3563:;3564:;3565:;\
    3565:1;3566:;3567:;3568:;3568:1;3569:;3570:;3571:;3572:;3573:;3573:1;3574:;3575:;3576:;357\
    6:1;3577:;3578:;3579:;3580:;3581:;3582:;3582:1;3583:"
/-- The recorded number of reversed routes for row 035. -/
def RouteRow035Reversals : ℕ := 701515076928062576898284100338963836804767472943103

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 302) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow035Reversals j.val == 1)
    (35, 0 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 302, RouteRow035Check j :=
  Scan338345.checkRow (w := 302) RouteRow035 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow035Reversals j == 1)
    (35, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 2) := doubleRoutes% "30:;51:10;51:0;114:00;226:;244:0;355:;548:\
    \x3b376:10;569:10;376:0;569:0;439:00;632:00;736:;800:;920:;818:0;938:0;1038:;1222:;1406:;1\
    678:;1406:1;1678:1;1941:;2111:;2278:;2442:;2603:;2761:;2916:;3068:;3218:;3218:1;3442:;3584\
    :;3585:;3586:;3587:;1425:10;1695:10;1059:10;1242:10;1956:10;2125:10;1460:000;1728:000;2771\
    :10;2925:10;2291:10;2454:10;2614:10;3225:10;3076:10;3447:10;3248:000;3588:;3589:;3590:;359\
    1:;3592:;3593:;3594:;3595:;3596:;3597:;3598:;3599:;3600:;3601:;3602:;3603:;3604:;3605:;360\
    6:;3607:;3608:;1425:0;1695:0;1956:0;2125:0;1059:0;1242:0;1460:01;1728:01;2771:0;2925:0;229\
    1:0;2454:0;2614:0;3225:0;3447:0;3076:0;3248:01;3588:0;3589:1;3590:1;3591:1;3592:1;3594:1;3\
    593:1;3595:1;3596:1;3597:1;3598:1;3599:1;3600:1;3602:1;3601:1;3603:1;3604:1;3605:1;3606:1;\
    3607:1;3608:1;3609:;3610:;3610:1;3611:;3612:;3613:;3614:;3614:1;3615:;3616:;3616:1;3617:;3\
    618:;3619:;3620:;3621:;3621:1;3622:;3623:;3623:1;3624:;3625:;3626:;3627:;3628:;3628:1;3629\
    :;3630:;3630:1;3631:;3632:;3633:;3634:;3635:;3636:;3636:1;2015:00;2183:00;1532:100;1798:10\
    0;1532:00;1798:00;1122:00;1304:00;2348:00;2510:00;2825:00;2978:00;2669:00;3497:00;3308:100\
    \x3b3308:00;3128:00;3637:;3638:;3639:;3640:;3641:;3642:;3642:1;3643:;3644:;3645:;3646:;364\
    7:;3648:;3649:;3649:1;3650:;3651:;3652:;3653:;3654:;3655:;3656:;3657:;3658:;3659:;3660:;36\
    61:;3662:;3663:;3664:;3665:;3666:;3667:;3668:;3669:;3670:;3671:;3672:;3673:;3674:;3675:;36\
    76:;3677:;3678:;3679:;3680:;3681:;3682:;3683:;3684:;3685:;3686:;3687:;3688:;3689:;3690:;36\
    91:;3656:1;3658:1;3657:1;3659:1;3660:1;3661:1;3662:1;3663:1;3664:1;3666:1;3665:1;3667:1;36\
    68:1;3669:1;3670:1;3671:1;3672:1;3673:1;3675:1;3674:1;3676:1;3677:1;3678:1;3679:1;3680:1;3\
    681:1;3682:1;3684:1;3683:1;3685:1;3686:1;3687:1;3688:1;3689:1;3690:1;3691:1;3692:;3693:;36\
    93:1;3694:;3695:;3696:;3697:;3697:1;3698:;3699:;3700:;3700:1;3701:;3702:;3703:;3704:;3705:\
    \x3b3705:1;3706:;3707:;3708:;3708:1;3709:;3710:;3711:;3712:;3713:;3713:1;3714:;3715:;3716:\
    \x3b3716:1;3717:;3718:;3719:;3720:;3721:;3722:;3722:1;3723:"
/-- The recorded number of reversed routes for row 036. -/
def RouteRow036Reversals : ℕ := 748283129322651470280841629067142061631385464995839

/-- The route validity condition for a column of row 036. -/
abbrev RouteRow036Check (j : Fin 302) : Prop :=
  let route := (RouteRow036[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow036Reversals j.val == 1)
    (36, 0 + j.val) = true

theorem RouteRow036OK : ∀ j : Fin 302, RouteRow036Check j :=
  Scan338345.checkRow (w := 302) RouteRow036 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow036Reversals j == 1)
    (36, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 2) := doubleRoutes% "31:;53:10;53:0;115:00;227:;246:0;356:;549:\
    \x3b378:10;571:10;378:0;571:0;440:00;633:00;737:;801:;921:;820:0;940:0;1039:;1223:;1407:;1\
    679:;1407:1;1679:1;1942:;2112:;2279:;2443:;2604:;2762:;2917:;3069:;3219:;3219:1;3443:;3585\
    :;3724:;3725:;3726:;1427:10;1697:10;1061:10;1244:10;1958:10;2127:10;1462:000;1730:000;2773\
    :10;2927:10;2293:10;2456:10;2616:10;3227:10;3078:10;3449:10;3250:000;3590:10;3727:;3728:;3\
    729:;3730:;3731:;3732:;3733:;3734:;3735:;3736:;3737:;3738:;3739:;3740:;3741:;3742:;3743:;3\
    744:;3745:;3746:;1427:0;1697:0;1958:0;2127:0;1061:0;1244:0;1462:01;1730:01;2773:0;2927:0;2\
    293:0;2456:0;2616:0;3227:0;3449:0;3078:0;3250:01;3590:0;3727:1;3728:0;3729:1;3730:1;3732:1\
    \x3b3731:1;3733:1;3734:1;3735:1;3736:1;3737:1;3738:1;3740:1;3739:1;3741:1;3742:1;3743:1;37\
    44:1;3745:1;3746:1;3747:;3748:;3748:1;3749:;3750:;3751:;3752:;3752:1;3753:;3754:;3754:1;37\
    55:;3756:;3757:;3758:;3759:;3759:1;3760:;3761:;3761:1;3762:;3763:;3764:;3765:;3766:;3766:1\
    \x3b3767:;3768:;3768:1;3769:;3770:;3771:;3772:;3773:;3774:;3774:1;2016:00;2184:00;1533:100\
    \x3b1799:100;1533:00;1799:00;1123:00;1305:00;2349:00;2511:00;2826:00;2979:00;2670:00;3498:\
    00;3309:100;3309:00;3129:00;3638:00;3775:;3776:;3777:;3778:;3779:;3779:1;3780:;3781:;3782:\
    \x3b3783:;3784:;3785:;3786:;3786:1;3787:;3788:;3789:;3790:;3791:;3792:;3793:;3794:;3795:;3\
    796:;3797:;3798:;3799:;3800:;3801:;3802:;3803:;3804:;3805:;3806:;3807:;3808:;3809:;3810:;3\
    811:;3812:;3813:;3814:;3815:;3816:;3817:;3818:;3819:;3820:;3821:;3822:;3823:;3824:;3825:;3\
    826:;3827:;3828:;3793:1;3795:1;3794:1;3796:1;3797:1;3798:1;3799:1;3800:1;3801:1;3803:1;380\
    2:1;3804:1;3805:1;3806:1;3807:1;3808:1;3809:1;3810:1;3812:1;3811:1;3813:1;3814:1;3815:1;38\
    16:1;3817:1;3818:1;3819:1;3821:1;3820:1;3822:1;3823:1;3824:1;3825:1;3826:1;3827:1;3828:1;3\
    829:;3830:;3830:1;3831:;3832:;3833:;3834:;3834:1;3835:;3836:;3837:;3837:1;3838:;3839:;3840\
    :;3841:;3842:;3842:1;3843:;3844:;3845:;3845:1;3846:;3847:;3848:;3849:;3850:;3850:1;3851:;3\
    852:;3853:;3853:1;3854:;3855:;3856:;3857:;3858:;3859:;3859:1;3860:"
/-- The recorded number of reversed routes for row 037. -/
def RouteRow037Reversals : ℕ := 1496571967636073764401286719742907640485666810232831

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 302) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow037Reversals j.val == 1)
    (37, 0 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 302, RouteRow037Check j :=
  Scan338345.checkRow (w := 302) RouteRow037 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow037Reversals j == 1)
    (37, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 038. -/
def RouteRow038 : Array (Route 2) := doubleRoutes% "32:;54:10;54:0;117:00;228:;247:0;357:;550:\
    \x3b379:10;572:10;379:0;572:0;442:00;635:00;738:;802:;922:;821:0;941:0;1040:;1224:;1408:;1\
    680:;1408:1;1680:1;1943:;2113:;2280:;2444:;2605:;2763:;2918:;3070:;3220:;3220:1;3444:;3586\
    :;3725:;3861:;3862:;1428:10;1698:10;1062:10;1245:10;1959:10;2128:10;1463:000;1731:000;2774\
    :10;2928:10;2294:10;2457:10;2617:10;3228:10;3079:10;3450:10;3251:000;3591:10;3863:;3729:10\
    \x3b3864:;3865:;3866:;3867:;3868:;3869:;3870:;3871:;3872:;3873:;3874:;3875:;3876:;3877:;38\
    78:;3879:;3880:;3881:;1428:0;1698:0;1959:0;2128:0;1062:0;1245:0;1463:01;1731:01;2774:0;292\
    8:0;2294:0;2457:0;2617:0;3228:0;3450:0;3079:0;3251:01;3591:0;3863:1;3729:0;3864:0;3865:1;3\
    867:1;3866:1;3868:1;3869:1;3870:1;3871:1;3872:1;3873:1;3875:1;3874:1;3876:1;3877:1;3878:1;\
    3879:1;3880:1;3881:1;3882:;3883:;3883:1;3884:;3885:;3886:;3887:;3887:1;3888:;3889:;3889:1;\
    3890:;3891:;3892:;3893:;3894:;3894:1;3895:;3896:;3896:1;3897:;3898:;3899:;3900:;3901:;3901\
    :1;3902:;3903:;3903:1;3904:;3905:;3906:;3907:;3908:;3909:;3909:1;2018:00;2186:00;1535:100;\
    1801:100;1535:00;1801:00;1125:00;1307:00;2351:00;2513:00;2828:00;2981:00;2672:00;3500:00;3\
    311:100;3311:00;3131:00;3640:00;3777:00;3910:;3911:;3912:;3913:;3913:1;3914:;3915:;3916:;3\
    917:;3918:;3919:;3920:;3920:1;3921:;3922:;3923:;3924:;3925:;3926:;3927:;3928:;3929:;3930:;\
    3931:;3932:;3933:;3934:;3935:;3936:;3937:;3938:;3939:;3940:;3941:;3942:;3943:;3944:;3945:;\
    3946:;3947:;3948:;3949:;3950:;3951:;3952:;3953:;3954:;3955:;3956:;3957:;3958:;3959:;3960:;\
    3961:;3962:;3927:1;3929:1;3928:1;3930:1;3931:1;3932:1;3933:1;3934:1;3935:1;3937:1;3936:1;3\
    938:1;3939:1;3940:1;3941:1;3942:1;3943:1;3944:1;3946:1;3945:1;3947:1;3948:1;3949:1;3950:1;\
    3951:1;3952:1;3953:1;3955:1;3954:1;3956:1;3957:1;3958:1;3959:1;3960:1;3961:1;3962:1;3963:;\
    3964:;3964:1;3965:;3966:;3967:;3968:;3968:1;3969:;3970:;3971:;3971:1;3972:;3973:;3974:;397\
    5:;3976:;3976:1;3977:;3978:;3979:;3979:1;3980:;3981:;3982:;3983:;3984:;3984:1;3985:;3986:;\
    3987:;3987:1;3988:;3989:;3990:;3991:;3992:;3993:;3993:1;3994:"
/-- The recorded number of reversed routes for row 038. -/
def RouteRow038Reversals : ℕ := 2993149644262918352642176901094439086424605652418559

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 302) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow038Reversals j.val == 1)
    (38, 0 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 302, RouteRow038Check j :=
  Scan338345.checkRow (w := 302) RouteRow038 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow038Reversals j == 1)
    (38, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 2) := doubleRoutes% "33:;52:10;52:0;116:00;229:;245:0;358:;551:\
    \x3b377:10;570:10;377:0;570:0;441:00;634:00;739:;803:;923:;819:0;939:0;1041:;1225:;1409:;1\
    681:;1409:1;1681:1;1944:;2114:;2281:;2445:;2606:;2764:;2919:;3071:;3221:;3221:1;3445:;3587\
    :;3726:;3862:;3995:;1426:10;1696:10;1060:10;1243:10;1957:10;2126:10;1461:000;1729:000;2772\
    :10;2926:10;2292:10;2455:10;2615:10;3226:10;3077:10;3448:10;3249:000;3589:10;3996:;3727:10\
    \x3b3863:10;3997:;3998:;3999:;4000:;4001:;4002:;4003:;4004:;4005:;4006:;4007:;4008:;4009:;\
    4010:;4011:;4012:;4013:;1426:0;1696:0;1957:0;2126:0;1060:0;1243:0;1461:01;1729:01;2772:0;2\
    926:0;2292:0;2455:0;2615:0;3226:0;3448:0;3077:0;3249:01;3589:0;3996:0;3727:0;3863:0;3997:1\
    \x3b3999:1;3998:1;4000:1;4001:1;4002:1;4003:1;4004:1;4005:1;4007:1;4006:1;4008:1;4009:1;40\
    10:1;4011:1;4012:1;4013:1;4014:;4015:;4015:1;4016:;4017:;4018:;4019:;4019:1;4020:;4021:;40\
    21:1;4022:;4023:;4024:;4025:;4026:;4026:1;4027:;4028:;4028:1;4029:;4030:;4031:;4032:;4033:\
    \x3b4033:1;4034:;4035:;4035:1;4036:;4037:;4038:;4039:;4040:;4041:;4041:1;2017:00;2185:00;1\
    534:100;1800:100;1534:00;1800:00;1124:00;1306:00;2350:00;2512:00;2827:00;2980:00;2671:00;3\
    499:00;3310:100;3310:00;3130:00;3639:00;3776:00;4042:;3910:00;4043:;4044:;4044:1;4045:;404\
    6:;4047:;4048:;4049:;4050:;4051:;4051:1;4052:;4053:;4054:;4055:;4056:;4057:;4058:;4059:;40\
    60:;4061:;4062:;4063:;4064:;4065:;4066:;4067:;4068:;4069:;4070:;4071:;4072:;4073:;4074:;40\
    75:;4076:;4077:;4078:;4079:;4080:;4081:;4082:;4083:;4084:;4085:;4086:;4087:;4088:;4089:;40\
    90:;4091:;4092:;4093:;4058:1;4060:1;4059:1;4061:1;4062:1;4063:1;4064:1;4065:1;4066:1;4068:\
    1;4067:1;4069:1;4070:1;4071:1;4072:1;4073:1;4074:1;4075:1;4077:1;4076:1;4078:1;4079:1;4080\
    :1;4081:1;4082:1;4083:1;4084:1;4086:1;4085:1;4087:1;4088:1;4089:1;4090:1;4091:1;4092:1;409\
    3:1;4094:;4095:;4095:1;4096:;4097:;4098:;4099:;4099:1;4100:;4101:;4102:;4102:1;4103:;4104:\
    \x3b4105:;4106:;4107:;4107:1;4108:;4109:;4110:;4110:1;4111:;4112:;4113:;4114:;4115:;4115:1\
    \x3b4116:;4117:;4118:;4118:1;4119:;4120:;4121:;4122:;4123:;4124:;4124:1;4125:"
/-- The recorded number of reversed routes for row 039. -/
def RouteRow039Reversals : ℕ := 8979460350770296705604549204062849752194678377152511

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 302) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow039Reversals j.val == 1)
    (39, 0 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 302, RouteRow039Check j :=
  Scan338345.checkRow (w := 302) RouteRow039 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow039Reversals j == 1)
    (39, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 061. -/
def RouteRow061 : Array (Route 2) := doubleRoutes% "55:;56:10;134:0;136:100;248:;249:10;380:;5\
    73:;381:10;574:10;459:0;652:0;461:100;654:100;740:;822:;942:;823:10;943:10;1063:;1246:;142\
    9:;1699:;1464:1;1732:1;1960:;2129:;2295:;2458:;2618:;2775:;2929:;3080:;3229:;3252:1;3451:;\
    3592:;3730:;3865:;3997:;1430:10;1700:10;1064:10;1247:10;1961:10;2130:10;1466:000;1734:000;\
    2776:10;2930:10;2296:10;2459:10;2619:10;3230:10;3081:10;3452:10;3254:000;3593:10;3998:10;3\
    731:10;3866:10;4126:;4127:;4128:;4129:;4130:;4131:;4132:;4133:;4134:;4135:;4136:;4137:;413\
    8:;4139:;4140:;4141:;4142:;1554:0;1820:0;2035:0;2203:0;1142:0;1324:0;1591:01;1857:01;2845:\
    0;2998:0;2368:0;2530:0;2689:0;3330:0;3517:0;3148:0;3367:01;3657:0;4059:0;3794:0;3928:0;414\
    3:;4144:;4145:;4146:;4147:;4148:;4149:;4150:;4151:;4152:;4153:;4154:;4155:;4156:;4157:;415\
    8:;4159:;4160:;4161:;4162:;4163:;4164:;4165:;4166:;4167:;4168:;4169:;4170:;4171:;4172:;417\
    3:;4174:;4175:;4176:;4177:;4178:;4179:;4180:;4181:;4182:;4183:;4184:;4185:;4186:;4187:;418\
    8:;4189:;4190:;4191:;4192:;4193:;4194:;4195:;2037:100;2205:100;1556:100;1822:100;1592:00;1\
    858:00;1144:100;1326:100;2370:100;2532:100;2847:100;3000:100;2691:100;3519:100;3332:100;33\
    68:00;3150:100;3659:100;3796:100;4061:100;3930:100;4196:;4197:;4198:;4199:;4200:;4201:;420\
    2:;4203:;4204:;4205:;4206:;4207:;4208:;4209:;4210:;4211:;4212:;4213:;4145:000;4214:;4215:;\
    4216:;4217:;4218:;4219:;4220:;4221:;4222:;4223:;4224:;4225:;4226:;4227:;4228:;4229:;4230:;\
    4231:;4232:;4233:;4234:;4235:;4236:;4237:;4238:;4239:;4240:;4241:;4242:;4243:;4244:;4245:;\
    4246:;4247:;4248:;4249:;4250:;4251:;4252:;4253:;4254:;4255:;4256:;4257:;4258:;4259:;4260:;\
    4261:;4262:;4263:;4264:;4265:;4266:;4267:;4268:;4269:;4270:;4271:;4272:;4273:;4274:;4275:;\
    4276:;4277:;4278:;4279:;4280:;4281:;4282:;4283:;4284:;4285:;4286:;4287:;4288:;4289:;4290:;\
    4291:;4292:;4293:;4294:;4295:;4296:;4297:;4298:;4299:;4300:;4301:;4302:;4303:;4304:;4305:;\
    4306:;4307:;4308:;4309:;4310:;4311:;4312:;4313:;4314:;4315:;4316:;4317:;4318:;4319:;4320:;\
    4321:;4322:;4323:"
/-- The recorded number of reversed routes for row 061. -/
def RouteRow061Reversals : ℕ := 3138562840309044405903776797299574673848842403186149949439

/-- The route validity condition for a column of row 061. -/
abbrev RouteRow061Check (j : Fin 302) : Prop :=
  let route := (RouteRow061[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow061Reversals j.val == 1)
    (61, 0 + j.val) = true

theorem RouteRow061OK : ∀ j : Fin 302, RouteRow061Check j :=
  Scan338345.checkRow (w := 302) RouteRow061 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow061Reversals j == 1)
    (61, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 063. -/
def RouteRow063 : Array (Route 2) := doubleRoutes% "57:;58:10;133:0;135:100;250:;251:10;382:;5\
    75:;383:10;576:10;458:0;651:0;460:100;653:100;741:;824:;944:;825:10;945:10;1065:;1248:;143\
    1:;1701:;1465:1;1733:1;1962:;2131:;2297:;2460:;2620:;2777:;2931:;3082:;3231:;3253:1;3453:;\
    3594:;3732:;3867:;3999:;1432:10;1702:10;1066:10;1249:10;1963:10;2132:10;1467:000;1735:000;\
    2778:10;2932:10;2298:10;2461:10;2621:10;3232:10;3083:10;3454:10;3255:000;3595:10;4000:10;3\
    733:10;3868:10;4128:;4129:10;4324:;4325:;4326:;4327:;4328:;4329:;4330:;4331:;4332:;4333:;4\
    334:;4335:;4336:;4337:;4338:;1553:0;1819:0;2034:0;2202:0;1141:0;1323:0;1589:01;1855:01;284\
    4:0;2997:0;2367:0;2529:0;2688:0;3329:0;3516:0;3147:0;3365:01;3656:0;4058:0;3793:0;3927:0;4\
    144:1;4339:;4213:0;4340:;4341:;4342:;4343:;4344:;4345:;4346:;4347:;4348:;4349:;4350:;4351:\
    \x3b4352:;4353:;4354:;4355:;4356:;4357:;4358:;4359:;4360:;4361:;4362:;4363:;4364:;4365:;43\
    66:;4367:;4368:;4369:;4370:;4371:;4372:;4373:;4374:;4375:;4376:;4377:;4378:;4379:;4380:;43\
    81:;4382:;4383:;4384:;4385:;4386:;4387:;4388:;4389:;2036:100;2204:100;1555:100;1821:100;15\
    90:00;1856:00;1143:100;1325:100;2369:100;2531:100;2846:100;2999:100;2690:100;3518:100;3331\
    :100;3366:00;3149:100;3658:100;3795:100;4060:100;3929:100;4390:;4391:;4392:;4393:;4394:;43\
    95:;4396:;4397:;4398:;4399:;4400:;4401:;4402:;4403:;4404:;4405:;4406:;4340:000;4146:000;44\
    07:;4214:100;4408:;4409:;4410:;4411:;4412:;4413:;4414:;4415:;4416:;4417:;4418:;4419:;4420:\
    \x3b4421:;4422:;4423:;4424:;4425:;4426:;4427:;4428:;4429:;4430:;4431:;4432:;4433:;4434:;44\
    35:;4436:;4437:;4438:;4439:;4440:;4441:;4248:01;4249:00;4442:;4443:;4444:;4445:;4446:;4447\
    :;4448:;4449:;4450:;4451:;4452:;4453:;4454:;4455:;4456:;4457:;4458:;4459:;4460:;4461:;4462\
    :;4463:;4464:;4465:;4466:;4467:;4468:;4469:;4470:;4471:;4472:;4473:;4474:;4475:;4476:;4477\
    :;4478:;4479:;4480:;4481:;4482:;4483:;4484:;4485:;4486:;4487:;4488:;4489:;4490:;4491:;4492\
    :;4493:;4494:;4495:;4496:;4497:;4498:;4499:;4500:;4501:;4502:;4503:;4504:;4505:;4506:;4507\
    :;4508:;4509:;4510:;4511:;4512:;4513:"
/-- The recorded number of reversed routes for row 063. -/
def RouteRow063Reversals : ℕ :=
    (certificateNumeral% "129407744004049275188894580030147657533726888289260411227897291866111\
    9")

/-- The route validity condition for a column of row 063. -/
abbrev RouteRow063Check (j : Fin 302) : Prop :=
  let route := (RouteRow063[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow063Reversals j.val == 1)
    (63, 0 + j.val) = true

theorem RouteRow063OK : ∀ j : Fin 302, RouteRow063Check j :=
  Scan338345.checkRow (w := 302) RouteRow063 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow063Reversals j == 1)
    (63, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 065. -/
def RouteRow065 : Array (Route 2) := doubleRoutes% "59:;61:10;138:0;137:100;252:;254:10;384:;5\
    77:;386:10;579:10;463:0;656:0;462:100;655:100;742:;826:;946:;828:10;948:10;1067:;1250:;143\
    3:;1703:;1468:1;1736:1;1964:;2133:;2299:;2462:;2622:;2779:;2933:;3084:;3233:;3256:1;3455:;\
    3596:;3734:;3869:;4001:;1435:10;1705:10;1069:10;1252:10;1966:10;2135:10;1470:000;1738:000;\
    2781:10;2935:10;2301:10;2464:10;2624:10;3235:10;3086:10;3457:10;3258:000;3598:10;4003:10;3\
    736:10;3871:10;4130:;4132:10;4326:;4328:10;4514:;4515:;4516:;4517:;4518:;4519:;4520:;4521:\
    \x3b4522:;4523:;4524:;4525:;4526:;1558:0;1824:0;2039:0;2207:0;1146:0;1328:0;1594:01;1860:0\
    1;2849:0;3002:0;2372:0;2534:0;2693:0;3334:0;3521:0;3152:0;3370:01;3661:0;4063:0;3798:0;393\
    2:0;4147:1;4341:1;4217:0;4409:0;4527:;4528:;4529:;4530:;4531:;4532:;4533:;4534:;4535:;4536\
    :;4537:;4538:;4539:;4540:;4541:;4542:;4543:;4544:;4545:;4546:;4547:;4548:;4549:;4550:;4551\
    :;4552:;4553:;4554:;4555:;4556:;4557:;4558:;4559:;4560:;4561:;4562:;4563:;4564:;4565:;4566\
    :;4567:;4568:;4569:;4570:;4571:;4572:;4573:;4574:;4575:;2038:100;2206:100;1557:100;1823:10\
    0;1593:00;1859:00;1145:100;1327:100;2371:100;2533:100;2848:100;3001:100;2692:100;3520:100;\
    3333:100;3369:00;3151:100;3660:100;3797:100;4062:100;3931:100;4576:;4577:;4578:;4579:;4580\
    :;4581:;4582:;4583:;4584:;4585:;4586:;4587:;4588:;4589:;4590:;4591:;4592:;4343:000;4149:00\
    0;4408:100;4216:100;4593:;4529:000;4594:;4595:;4596:;4597:;4598:;4599:;4600:;4601:;4602:;4\
    603:;4604:;4605:;4606:;4607:;4608:;4609:;4610:;4611:;4612:;4613:;4614:;4615:;4616:;4617:;4\
    618:;4619:;4620:;4621:;4622:;4623:;4443:01;4442:00;4253:01;4252:00;4624:;4625:;4626:;4627:\
    \x3b4628:;4629:;4630:;4631:;4632:;4633:;4634:;4635:;4636:;4637:;4638:;4639:;4640:;4641:;46\
    42:;4643:;4644:;4645:;4646:;4647:;4648:;4649:;4650:;4651:;4652:;4653:;4654:;4655:;4656:;46\
    57:;4658:;4659:;4660:;4661:;4662:;4663:;4664:;4665:;4666:;4667:;4668:;4669:;4670:;4671:;46\
    72:;4673:;4674:;4675:;4676:;4677:;4678:;4679:;4680:;4681:;4682:;4683:;4684:;4685:;4686:;46\
    87:;4688:;4689:;4690:;4691:;4692:;4693:;4694:;4695:"
/-- The recorded number of reversed routes for row 065. -/
def RouteRow065Reversals : ℕ :=
    (certificateNumeral% "161759680010279434504343010822023424823612186670918099817598663262207\
    9")

/-- The route validity condition for a column of row 065. -/
abbrev RouteRow065Check (j : Fin 302) : Prop :=
  let route := (RouteRow065[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow065Reversals j.val == 1)
    (65, 0 + j.val) = true

theorem RouteRow065OK : ∀ j : Fin 302, RouteRow065Check j :=
  Scan338345.checkRow (w := 302) RouteRow065 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow065Reversals j == 1)
    (65, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 066. -/
def RouteRow066 : Array (Route 2) := doubleRoutes% "60:;62:10;139:0;140:100;253:;255:10;385:;5\
    78:;387:10;580:10;464:0;657:0;465:100;658:100;743:;827:;947:;829:10;949:10;1068:;1251:;143\
    4:;1704:;1469:1;1737:1;1965:;2134:;2300:;2463:;2623:;2780:;2934:;3085:;3234:;3257:1;3456:;\
    3597:;3735:;3870:;4002:;1436:10;1706:10;1070:10;1253:10;1967:10;2136:10;1471:000;1739:000;\
    2782:10;2936:10;2302:10;2465:10;2625:10;3236:10;3087:10;3458:10;3259:000;3599:10;4004:10;3\
    737:10;3872:10;4131:;4133:10;4327:;4329:10;4515:;4696:;4517:10;4697:;4698:;4699:;4700:;470\
    1:;4702:;4703:;4704:;4705:;4706:;1559:0;1825:0;2040:0;2208:0;1147:0;1329:0;1595:01;1861:01\
    \x3b2850:0;3003:0;2373:0;2535:0;2694:0;3335:0;3522:0;3153:0;3371:01;3662:0;4064:0;3799:0;3\
    933:0;4148:1;4342:1;4218:0;4410:0;4528:1;4707:;4594:0;4708:;4709:;4710:;4711:;4712:;4713:;\
    4714:;4715:;4716:;4717:;4718:;4719:;4720:;4721:;4722:;4723:;4724:;4725:;4726:;4727:;4728:;\
    4729:;4730:;4731:;4732:;4733:;4734:;4735:;4736:;4737:;4738:;4739:;4740:;4741:;4742:;4743:;\
    4744:;4745:;4746:;4747:;4748:;4749:;4750:;4751:;4752:;4753:;2041:100;2209:100;1560:100;182\
    6:100;1596:00;1862:00;1148:100;1330:100;2374:100;2536:100;2851:100;3004:100;2695:100;3523:\
    100;3336:100;3372:00;3154:100;3663:100;3800:100;4065:100;3934:100;4754:;4755:;4756:;4757:;\
    4758:;4759:;4760:;4761:;4762:;4763:;4764:;4765:;4766:;4767:;4768:;4769:;4770:;4344:000;415\
    0:000;4411:100;4219:100;4595:100;4530:000;4708:000;4771:;4772:;4773:;4774:;4775:;4776:;477\
    7:;4778:;4779:;4780:;4781:;4782:;4783:;4784:;4785:;4786:;4787:;4788:;4789:;4790:;4791:;479\
    2:;4793:;4794:;4795:;4796:;4797:;4798:;4799:;4444:01;4445:00;4254:01;4255:00;4627:00;4626:\
    01;4800:;4801:;4802:;4803:;4804:;4805:;4806:;4807:;4808:;4809:;4810:;4811:;4812:;4813:;481\
    4:;4815:;4816:;4817:;4818:;4819:;4820:;4821:;4822:;4823:;4824:;4825:;4826:;4827:;4828:;482\
    9:;4830:;4831:;4832:;4833:;4834:;4835:;4836:;4837:;4838:;4839:;4840:;4841:;4842:;4843:;484\
    4:;4845:;4846:;4847:;4848:;4849:;4850:;4851:;4852:;4853:;4854:;4855:;4856:;4857:;4858:;485\
    9:;4860:;4861:;4862:;4863:;4864:;4865:;4866:;4867:;4868:;4869:"
/-- The recorded number of reversed routes for row 066. -/
def RouteRow066Reversals : ℕ :=
    (certificateNumeral% "679390656032125922032723062020471912608931294816833166693776571446067\
    1")

/-- The route validity condition for a column of row 066. -/
abbrev RouteRow066Check (j : Fin 302) : Prop :=
  let route := (RouteRow066[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow066Reversals j.val == 1)
    (66, 0 + j.val) = true

theorem RouteRow066OK : ∀ j : Fin 302, RouteRow066Check j :=
  Scan338345.checkRow (w := 302) RouteRow066 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow066Reversals j == 1)
    (66, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 069. -/
def RouteRow069 : Array (Route 2) := doubleRoutes% "63:;64:10;142:0;144:100;256:;257:10;388:;5\
    81:;389:10;582:10;467:0;660:0;469:100;662:100;744:;830:;950:;831:10;951:10;1071:;1254:;143\
    7:;1707:;1472:1;1740:1;1968:;2137:;2303:;2466:;2626:;2783:;2937:;3088:;3237:;3260:1;3459:;\
    3600:;3738:;3873:;4005:;1438:10;1708:10;1072:10;1255:10;1969:10;2138:10;1474:000;1742:000;\
    2784:10;2938:10;2304:10;2467:10;2627:10;3238:10;3089:10;3460:10;3262:000;3601:10;4006:10;3\
    739:10;3874:10;4134:;4135:10;4330:;4331:10;4518:;4698:;4519:10;4699:10;4870:;4871:;4872:;4\
    873:;4874:;4875:;4876:;4877:;4878:;1562:0;1828:0;2043:0;2211:0;1150:0;1332:0;1599:01;1865:\
    01;2853:0;3006:0;2376:0;2538:0;2697:0;3338:0;3525:0;3156:0;3375:01;3665:0;4067:0;3802:0;39\
    36:0;4151:1;4345:1;4221:0;4413:0;4531:1;4709:1;4597:0;4773:0;4879:;4880:;4881:;4882:;4883:\
    \x3b4884:;4885:;4886:;4887:;4888:;4889:;4890:;4891:;4892:;4893:;4894:;4895:;4896:;4897:;48\
    98:;4899:;4900:;4901:;4902:;4903:;4904:;4905:;4906:;4907:;4908:;4909:;4910:;4911:;4912:;49\
    13:;4914:;4915:;4916:;4917:;4918:;4919:;4920:;4921:;4922:;4923:;2045:100;2213:100;1564:100\
    \x3b1830:100;1600:00;1866:00;1152:100;1334:100;2378:100;2540:100;2855:100;3008:100;2699:10\
    0;3527:100;3340:100;3376:00;3158:100;3667:100;3804:100;4069:100;3938:100;4924:;4925:;4926:\
    \x3b4927:;4928:;4929:;4930:;4931:;4932:;4933:;4934:;4935:;4936:;4937:;4938:;4939:;4940:;43\
    47:000;4153:000;4415:100;4223:100;4599:100;4533:000;4711:000;4775:100;4941:;4881:000;4942:\
    \x3b4943:;4944:;4945:;4946:;4947:;4948:;4949:;4950:;4951:;4952:;4953:;4954:;4955:;4956:;49\
    57:;4958:;4959:;4960:;4961:;4962:;4963:;4964:;4965:;4966:;4967:;4448:01;4449:00;4258:01;42\
    59:00;4631:00;4630:01;4804:01;4805:00;4968:;4969:;4970:;4971:;4972:;4973:;4974:;4975:;4976\
    :;4977:;4978:;4979:;4980:;4981:;4982:;4983:;4984:;4985:;4986:;4987:;4988:;4989:;4990:;4991\
    :;4992:;4993:;4994:;4995:;4996:;4997:;4998:;4999:;5000:;5001:;5002:;5003:;5004:;5005:;5006\
    :;5007:;5008:;5009:;5010:;5011:;5012:;5013:;5014:;5015:;5016:;5017:;5018:;5019:;5020:;5021\
    :;5022:;5023:;5024:;5025:;5026:;5027:;5028:;5029:;5030:;5031:;5032:;5033:;5034:;5035:"
/-- The recorded number of reversed routes for row 069. -/
def RouteRow069Reversals : ℕ :=
    (certificateNumeral% "274991456016972868602933671292495217912572785392744954905407943553843\
    19")

/-- The route validity condition for a column of row 069. -/
abbrev RouteRow069Check (j : Fin 302) : Prop :=
  let route := (RouteRow069[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow069Reversals j.val == 1)
    (69, 0 + j.val) = true

theorem RouteRow069OK : ∀ j : Fin 302, RouteRow069Check j :=
  Scan338345.checkRow (w := 302) RouteRow069 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow069Reversals j == 1)
    (69, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 071. -/
def RouteRow071 : Array (Route 2) := doubleRoutes% "65:;66:10;141:0;143:100;258:;259:10;390:;5\
    83:;391:10;584:10;466:0;659:0;468:100;661:100;745:;832:;952:;833:10;953:10;1073:;1256:;143\
    9:;1709:;1473:1;1741:1;1970:;2139:;2305:;2468:;2628:;2785:;2939:;3090:;3239:;3261:1;3461:;\
    3602:;3740:;3875:;4007:;1440:10;1710:10;1074:10;1257:10;1971:10;2140:10;1475:000;1743:000;\
    2786:10;2940:10;2306:10;2469:10;2629:10;3240:10;3091:10;3462:10;3263:000;3603:10;4008:10;3\
    741:10;3876:10;4136:;4137:10;4332:;4333:10;4520:;4700:;4521:10;4701:10;4872:;4873:10;5036:\
    \x3b5037:;5038:;5039:;5040:;5041:;5042:;1561:0;1827:0;2042:0;2210:0;1149:0;1331:0;1597:01;\
    1863:01;2852:0;3005:0;2375:0;2537:0;2696:0;3337:0;3524:0;3155:0;3373:01;3664:0;4066:0;3801\
    :0;3935:0;4152:1;4346:1;4220:0;4412:0;4532:1;4710:1;4596:0;4772:0;4880:1;5043:;4941:0;5044\
    :;5045:;5046:;5047:;5048:;5049:;5050:;5051:;5052:;5053:;5054:;5055:;5056:;5057:;5058:;5059\
    :;5060:;5061:;5062:;5063:;5064:;5065:;5066:;5067:;5068:;5069:;5070:;5071:;5072:;5073:;5074\
    :;5075:;5076:;5077:;5078:;5079:;5080:;5081:;5082:;5083:;5084:;5085:;2044:100;2212:100;1563\
    :100;1829:100;1598:00;1864:00;1151:100;1333:100;2377:100;2539:100;2854:100;3007:100;2698:1\
    00;3526:100;3339:100;3374:00;3157:100;3666:100;3803:100;4068:100;3937:100;5086:;5087:;5088\
    :;5089:;5090:;5091:;5092:;5093:;5094:;5095:;5096:;5097:;5098:;5099:;5100:;5101:;5102:;4348\
    :000;4154:000;4414:100;4222:100;4598:100;4534:000;4712:000;4774:100;5044:000;4882:000;5103\
    :;4942:100;5104:;5105:;5106:;5107:;5108:;5109:;5110:;5111:;5112:;5113:;5114:;5115:;5116:;5\
    117:;5118:;5119:;5120:;5121:;5122:;5123:;5124:;5125:;5126:;5127:;4446:01;4447:00;4256:01;4\
    257:00;4629:00;4628:01;4802:01;4803:00;5128:;5129:;4968:01;4969:00;5130:;5131:;5132:;5133:\
    \x3b5134:;5135:;5136:;5137:;5138:;5139:;5140:;5141:;5142:;5143:;5144:;5145:;5146:;5147:;51\
    48:;5149:;5150:;5151:;5152:;5153:;5154:;5155:;5156:;5157:;5158:;5159:;5160:;5161:;5162:;51\
    63:;5164:;5165:;5166:;5167:;5168:;5169:;5170:;5171:;5172:;5173:;5174:;5175:;5176:;5177:;51\
    78:;5179:;5180:;5181:;5182:;5183:;5184:;5185:;5186:;5187:;5188:;5189:;5190:;5191:;5192:;51\
    93:"
/-- The recorded number of reversed routes for row 071. -/
def RouteRow071Reversals : ℕ :=
    (certificateNumeral% "358782970251259959256744376638516158217489421443275844578742207145574\
    399")

/-- The route validity condition for a column of row 071. -/
abbrev RouteRow071Check (j : Fin 302) : Prop :=
  let route := (RouteRow071[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow071Reversals j.val == 1)
    (71, 0 + j.val) = true

theorem RouteRow071OK : ∀ j : Fin 302, RouteRow071Check j :=
  Scan338345.checkRow (w := 302) RouteRow071 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow071Reversals j == 1)
    (71, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 073. -/
def RouteRow073 : Array (Route 2) := doubleRoutes% "67:;67:10;145:0;145:100;260:;260:10;392:;5\
    85:;392:10;585:10;470:0;663:0;470:100;663:100;746:;834:;954:;834:10;954:10;1075:;1258:;144\
    1:;1711:;1476:1;1744:1;1972:;2141:;2307:;2470:;2630:;2787:;2941:;3092:;3241:;3264:1;3463:;\
    3604:;3742:;3877:;4009:;1441:10;1711:10;1075:10;1258:10;1972:10;2141:10;1476:000;1744:000;\
    2787:10;2941:10;2307:10;2470:10;2630:10;3241:10;3092:10;3463:10;3264:000;3604:10;4009:10;3\
    742:10;3877:10;4138:;4138:10;4334:;4334:10;4522:;4702:;4522:10;4702:10;4874:;4874:10;5038:\
    \x3b5038:10;5194:;5195:;5196:;5195:10;5196:10;1565:0;1831:0;2046:0;2214:0;1153:0;1335:0;16\
    01:01;1867:01;2856:0;3009:0;2379:0;2541:0;2700:0;3341:0;3528:0;3159:0;3377:01;3668:0;4070:\
    0;3805:0;3939:0;4155:1;4349:1;4224:0;4416:0;4535:1;4713:1;4600:0;4776:0;4883:1;5045:1;4944\
    :0;5104:0;5197:;5198:;5199:;5200:;5201:;5202:;5203:;5204:;5205:;5206:;5207:;5208:;5209:;52\
    10:;5211:;5212:;5213:;5214:;5215:;5216:;5217:;5218:;5219:;5220:;5221:;5222:;5223:;5224:;52\
    25:;5226:;5227:;5228:;5229:;5230:;5231:;5232:;5233:;5234:;5235:;5236:;5237:;2046:100;2214:\
    100;1565:100;1831:100;1601:00;1867:00;1153:100;1335:100;2379:100;2541:100;2856:100;3009:10\
    0;2700:100;3528:100;3341:100;3377:00;3159:100;3668:100;3805:100;4070:100;3939:100;5203:10;\
    5202:10;5205:10;5204:10;5207:10;5208:10;5206:10;5209:10;5211:10;5210:10;5213:10;5212:10;52\
    14:10;5216:10;5217:10;5215:10;5218:10;4349:000;4155:000;4416:100;4224:100;4600:100;4535:00\
    0;4713:000;4776:100;5045:000;4883:000;5104:100;4944:100;5197:10;5200:10;5198:10;5199:10;52\
    01:10;5220:10;5219:10;5222:10;5221:10;5225:10;5226:10;5223:10;5224:10;5227:10;5229:10;5228\
    :10;5231:10;5230:10;5232:10;5235:10;5236:10;5233:10;5234:10;5237:10;4450:01;4450:00;4260:0\
    1;4260:00;4632:00;4632:01;4806:01;4806:00;5130:01;5130:00;4972:01;4972:00;5238:;5239:;5239\
    :10;5240:;5240:10;5241:;5242:;5243:;5244:;5245:;5246:;5247:;5248:;5249:;5250:;5251:;5252:;\
    5253:;5254:;5255:;5256:;5257:;5258:;5259:;5242:10;5241:10;5244:10;5243:10;5247:10;5245:10;\
    5246:10;5249:10;5248:10;5251:10;5250:10;5253:10;5252:10;5254:10;5257:10;5255:10;5256:10;52\
    59:10;5258:10;5260:;5260:10;5261:;5261:10;5262:;5263:;5262:10;5263:10;5264:;5264:10;5265:;\
    5265:10;5266:;5266:10;5267:;5268:;5269:;5268:10;5269:10;5270:;5270:10"
/-- The recorded number of reversed routes for row 073. -/
def RouteRow073Reversals : ℕ :=
    (certificateNumeral% "441603926414353662750220437261382425740866484480141903418115375237169\
    151")

/-- The route validity condition for a column of row 073. -/
abbrev RouteRow073Check (j : Fin 302) : Prop :=
  let route := (RouteRow073[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow073Reversals j.val == 1)
    (73, 0 + j.val) = true

theorem RouteRow073OK : ∀ j : Fin 302, RouteRow073Check j :=
  Scan338345.checkRow (w := 302) RouteRow073 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow073Reversals j == 1)
    (73, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 074. -/
def RouteRow074 : Array (Route 2) := doubleRoutes% "68:;70:10;147:0;146:100;261:;263:10;393:;5\
    86:;395:10;588:10;472:0;665:0;471:100;664:100;747:;835:;955:;837:10;957:10;1076:;1259:;144\
    2:;1712:;1477:1;1745:1;1973:;2142:;2308:;2471:;2631:;2788:;2942:;3093:;3242:;3265:1;3464:;\
    3605:;3743:;3878:;4010:;1444:10;1714:10;1078:10;1261:10;1975:10;2144:10;1479:000;1747:000;\
    2790:10;2944:10;2310:10;2473:10;2633:10;3244:10;3095:10;3466:10;3267:000;3607:10;4012:10;3\
    745:10;3880:10;4139:;4141:10;4335:;4337:10;4523:;4703:;4525:10;4705:10;4875:;4877:10;5039:\
    \x3b5041:10;5195:;5271:;5272:;5273:;5274:;1567:0;1833:0;2048:0;2216:0;1155:0;1337:0;1603:0\
    1;1869:01;2858:0;3011:0;2381:0;2543:0;2702:0;3343:0;3530:0;3161:0;3379:01;3670:0;4072:0;38\
    07:0;3941:0;4156:1;4350:1;4226:0;4418:0;4536:1;4714:1;4602:0;4778:0;4884:1;5046:1;4946:0;5\
    106:0;5198:1;5275:;5276:;5277:;5278:;5279:;5280:;5281:;5282:;5283:;5284:;5285:;5286:;5287:\
    \x3b5288:;5289:;5290:;5291:;5292:;5293:;5294:;5295:;5296:;5297:;5298:;5299:;5300:;5301:;53\
    02:;5303:;5304:;5305:;5306:;5307:;5308:;5309:;5310:;5311:;5312:;5313:;5314:;2047:100;2215:\
    100;1566:100;1832:100;1602:00;1868:00;1154:100;1336:100;2380:100;2542:100;2857:100;3010:10\
    0;2701:100;3529:100;3342:100;3378:00;3160:100;3669:100;3806:100;4071:100;3940:100;5315:;53\
    16:;5317:;5318:;5319:;5320:;5321:;5322:;5323:;5324:;5325:;5326:;5327:;5328:;5329:;5330:;53\
    31:;4352:000;4158:000;4417:100;4225:100;4601:100;4538:000;4716:000;4777:100;5048:000;4886:\
    000;5105:100;4945:100;5200:000;5332:;5277:000;5333:;5334:;5335:;5336:;5337:;5338:;5339:;53\
    40:;5341:;5342:;5343:;5344:;5345:;5346:;5347:;5348:;5349:;5350:;5351:;5352:;5353:;4452:01;\
    4451:00;4262:01;4261:00;4633:00;4634:01;4808:01;4807:00;5132:01;5131:00;4974:01;4973:00;52\
    39:00;5354:;5355:;5356:;5357:;5358:;5359:;5360:;5361:;5362:;5363:;5364:;5365:;5366:;5367:;\
    5368:;5369:;5370:;5371:;5372:;5373:;5374:;5375:;5376:;5377:;5378:;5379:;5380:;5381:;5382:;\
    5383:;5384:;5385:;5386:;5387:;5388:;5389:;5390:;5391:;5392:;5393:;5394:;5395:;5396:;5397:;\
    5398:;5399:;5400:;5401:;5402:;5403:;5404:;5405:;5406:;5407:;5408:;5409:;5410:;5411:;5412:;\
    5413:;5414:;5415:;5416:"
/-- The recorded number of reversed routes for row 074. -/
def RouteRow074Reversals : ℕ :=
    (certificateNumeral% "883315692641088506031224617957951296547156859178767561371403769721389\
    055")

/-- The route validity condition for a column of row 074. -/
abbrev RouteRow074Check (j : Fin 302) : Prop :=
  let route := (RouteRow074[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow074Reversals j.val == 1)
    (74, 0 + j.val) = true

theorem RouteRow074OK : ∀ j : Fin 302, RouteRow074Check j :=
  Scan338345.checkRow (w := 302) RouteRow074 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow074Reversals j == 1)
    (74, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 075. -/
def RouteRow075 : Array (Route 2) := doubleRoutes% "69:;71:10;148:0;149:100;262:;264:10;394:;5\
    87:;396:10;589:10;473:0;666:0;474:100;667:100;748:;836:;956:;838:10;958:10;1077:;1260:;144\
    3:;1713:;1478:1;1746:1;1974:;2143:;2309:;2472:;2632:;2789:;2943:;3094:;3243:;3266:1;3465:;\
    3606:;3744:;3879:;4011:;1445:10;1715:10;1079:10;1262:10;1976:10;2145:10;1480:000;1748:000;\
    2791:10;2945:10;2311:10;2474:10;2634:10;3245:10;3096:10;3467:10;3268:000;3608:10;4013:10;3\
    746:10;3881:10;4140:;4142:10;4336:;4338:10;4524:;4704:;4526:10;4706:10;4876:;4878:10;5040:\
    \x3b5042:10;5196:;5272:;5417:;5274:10;5418:;1568:0;1834:0;2049:0;2217:0;1156:0;1338:0;1604\
    :01;1870:01;2859:0;3012:0;2382:0;2544:0;2703:0;3344:0;3531:0;3162:0;3380:01;3671:0;4073:0;\
    3808:0;3942:0;4157:1;4351:1;4227:0;4419:0;4537:1;4715:1;4603:0;4779:0;4885:1;5047:1;4947:0\
    \x3b5107:0;5199:1;5276:1;5419:;5333:0;5420:;5421:;5422:;5423:;5424:;5425:;5426:;5427:;5428\
    :;5429:;5430:;5431:;5432:;5433:;5434:;5435:;5436:;5437:;5438:;5439:;5440:;5441:;5442:;5443\
    :;5444:;5445:;5446:;5447:;5448:;5449:;5450:;5451:;5452:;5453:;5454:;5455:;5456:;2050:100;2\
    218:100;1569:100;1835:100;1605:00;1871:00;1157:100;1339:100;2383:100;2545:100;2860:100;301\
    3:100;2704:100;3532:100;3345:100;3381:00;3163:100;3672:100;3809:100;4074:100;3943:100;5457\
    :;5458:;5459:;5460:;5461:;5462:;5463:;5464:;5465:;5466:;5467:;5468:;5469:;5470:;5471:;5472\
    :;5473:;4353:000;4159:000;4420:100;4228:100;4604:100;4539:000;4717:000;4780:100;5049:000;4\
    887:000;5108:100;4948:100;5201:000;5334:100;5278:000;5420:000;5474:;5475:;5476:;5477:;5478\
    :;5479:;5480:;5481:;5482:;5483:;5484:;5485:;5486:;5487:;5488:;5489:;5490:;5491:;5492:;5493\
    :;4453:01;4454:00;4263:01;4264:00;4636:00;4635:01;4809:01;4810:00;5133:01;5134:00;4975:01;\
    4976:00;5240:01;5357:00;5356:01;5494:;5495:;5496:;5497:;5498:;5499:;5500:;5501:;5502:;5503\
    :;5504:;5505:;5506:;5507:;5508:;5509:;5510:;5511:;5512:;5513:;5514:;5515:;5516:;5517:;5518\
    :;5519:;5520:;5521:;5522:;5523:;5524:;5525:;5526:;5527:;5528:;5529:;5530:;5531:;5532:;5533\
    :;5534:;5535:;5536:;5537:;5538:;5539:;5540:;5541:;5542:;5543:;5544:;5545:;5546:;5547:;5548\
    :;5549:;5550:;5551:;5552:;5553:;5554:"
/-- The recorded number of reversed routes for row 075. -/
def RouteRow075Reversals : ℕ :=
    (certificateNumeral% "353358628987294252217653048009400755400799069288585270377743465962274\
    8159")

/-- The route validity condition for a column of row 075. -/
abbrev RouteRow075Check (j : Fin 302) : Prop :=
  let route := (RouteRow075[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow075Reversals j.val == 1)
    (75, 0 + j.val) = true

theorem RouteRow075OK : ∀ j : Fin 302, RouteRow075Check j :=
  Scan338345.checkRow (w := 302) RouteRow075 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow075Reversals j == 1)
    (75, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 116. -/
def RouteRow116 : Array (Route 2) := doubleRoutes% "72:;119:10;119:0;74:00;265:;292:0;397:;590\
    :;444:10;637:10;444:0;637:0;399:00;592:00;749:;839:;959:;866:0;986:0;1080:;1263:;1481:;174\
    9:;1481:1;1749:1;1977:;2146:;2312:;2475:;2635:;2792:;2946:;3097:;3269:;3269:1;3468:;3609:;\
    3747:;3882:;4014:;1537:10;1803:10;1127:10;1309:10;2020:10;2188:10;1538:000;1804:000;2830:1\
    0;2983:10;2353:10;2515:10;2674:10;3313:10;3133:10;3502:10;3314:000;3642:10;4044:10;3779:10\
    \x3b3913:10;4160:;4197:10;4354:;4391:10;4540:;4718:;4577:10;4755:10;4888:;4925:10;5050:;50\
    87:10;5202:;5279:;5421:;5316:10;5458:10;1537:0;1803:0;2020:0;2188:0;1127:0;1309:0;1538:01;\
    1804:01;2830:0;2983:0;2353:0;2515:0;2674:0;3313:0;3502:0;3133:0;3314:01;3642:0;4044:0;3779\
    :0;3913:0;4160:1;4354:1;4197:0;4391:0;4540:1;4718:1;4577:0;4755:0;4888:1;5050:1;4925:0;508\
    7:0;5202:1;5279:1;5421:1;5316:0;5458:0;5555:;5556:;5556:1;5557:;5558:;5559:;5560:;5560:1;5\
    561:;5562:;5562:1;5563:;5564:;5565:;5566:;5567:;5567:1;5568:;5569:;5569:1;5570:;5571:;5572\
    :;5573:;5574:;5574:1;5575:;5576:;5576:1;5577:;5578:;5579:;5580:;5581:;5582:;5582:1;1979:00\
    \x3b2148:00;1484:100;1752:100;1484:00;1752:00;1082:00;1265:00;2314:00;2477:00;2794:00;2948\
    :00;2637:00;3470:00;3272:100;3272:00;3099:00;3611:00;3749:00;4016:00;3884:00;5583:;5584:;5\
    584:0;5585:;5586:;5587:;5588:;5589:;5590:;5591:;5591:1;5592:;5593:;5594:;5595:;5596:;5597:\
    \x3b4392:000;4198:000;4357:100;4163:100;4543:100;4578:000;4756:000;4721:100;5088:000;4926:\
    000;5053:100;4891:100;5205:100;5282:100;5317:000;5459:000;5424:100;5598:;5599:;5600:;5601:\
    \x3b5602:;5603:;5604:;5605:;5606:;5607:;5608:;5609:;5610:;5611:;5612:;5613:;5614:;5615:;56\
    16:;4392:01;4357:00;4198:01;4163:00;4543:00;4578:01;4756:01;4721:00;5088:01;5053:00;4926:0\
    1;4891:00;5205:00;5282:00;5317:01;5459:01;5424:00;5598:1;5600:1;5599:1;5601:1;5602:1;5603:\
    1;5604:1;5605:1;5606:1;5607:1;5609:1;5608:1;5610:1;5611:1;5612:1;5613:1;5614:1;5615:1;5616\
    :1;5617:;5618:;5618:1;5619:;5620:;5621:;5622:;5622:1;5623:;5624:;5625:;5625:1;5626:;5627:;\
    5628:;5629:;5630:;5630:1;5631:;5632:;5633:;5633:1;5634:;5635:;5636:;5637:;5638:;5638:1;563\
    9:;5640:;5641:;5641:1;5642:;5643:;5644:;5645:;5646:;5647:;5647:1;5648:"
/-- The recorded number of reversed routes for row 116. -/
def RouteRow116Reversals : ℕ :=
    (certificateNumeral% "141346686786460925345567813478382632497583497938849717770418759555067\
    41247")

/-- The route validity condition for a column of row 116. -/
abbrev RouteRow116Check (j : Fin 302) : Prop :=
  let route := (RouteRow116[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow116Reversals j.val == 1)
    (116, 0 + j.val) = true

theorem RouteRow116OK : ∀ j : Fin 302, RouteRow116Check j :=
  Scan338345.checkRow (w := 302) RouteRow116 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow116Reversals j == 1)
    (116, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 117. -/
def RouteRow117 : Array (Route 2) := doubleRoutes% "73:;118:10;120:0;73:100;266:;291:10;398:;5\
    91:;443:10;636:10;445:0;638:0;398:100;591:100;750:;840:;960:;865:10;985:10;1081:;1264:;148\
    2:;1750:;1483:1;1751:1;1978:;2147:;2313:;2476:;2636:;2793:;2947:;3098:;3270:;3271:1;3469:;\
    3610:;3748:;3883:;4015:;1536:10;1802:10;1126:10;1308:10;2019:10;2187:10;1536:000;1802:000;\
    2829:10;2982:10;2352:10;2514:10;2673:10;3312:10;3132:10;3501:10;3312:000;3641:10;4043:10;3\
    778:10;3912:10;4161:;4196:10;4355:;4390:10;4541:;4719:;4576:10;4754:10;4889:;4924:10;5051:\
    \x3b5086:10;5203:;5280:;5422:;5315:10;5457:10;1539:0;1805:0;2021:0;2189:0;1128:0;1310:0;15\
    39:01;1805:01;2831:0;2984:0;2354:0;2516:0;2675:0;3315:0;3503:0;3134:0;3315:01;3643:0;4045:\
    0;3780:0;3914:0;4162:1;4356:1;4199:0;4393:0;4542:1;4720:1;4579:0;4757:0;4890:1;5052:1;4927\
    :0;5089:0;5204:1;5281:1;5423:1;5318:0;5460:0;5556:;5649:;5650:;5556:100;5651:;5652:;5653:;\
    5654:;5655:;5656:;5657:;5655:100;5658:;5659:;5660:;5661:;5662:;5663:;5664:;5665:;5666:;566\
    7:;5668:;5669:;5670:;5671:;5672:;5673:;5674:;5675:;5676:;5677:;5678:;5679:;5680:;5681:;197\
    8:100;2147:100;1482:100;1750:100;1483:00;1751:00;1081:100;1264:100;2313:100;2476:100;2793:\
    100;2947:100;2636:100;3469:100;3270:100;3271:00;3098:100;3610:100;3748:100;4015:100;3883:1\
    00;5682:;5583:10;5585:0;5682:000;5683:;5684:;5685:;5684:100;5686:;5687:;5688:;5686:100;568\
    9:;5690:;5691:;5692:;5691:100;4390:000;4196:000;4355:100;4161:100;4541:100;4576:000;4754:0\
    00;4719:100;5086:000;4924:000;5051:100;4889:100;5203:100;5280:100;5315:000;5457:000;5422:1\
    00;5693:;5694:;5695:;5693:100;5696:;5697:;5698:;5699:;5697:100;5700:;5701:;5702:;5700:100;\
    5703:;5704:;5705:;5706:;5707:;5705:100;4393:01;4356:00;4199:01;4162:00;4542:00;4579:01;475\
    7:01;4720:00;5089:01;5052:00;4927:01;4890:00;5204:00;5281:00;5318:01;5460:01;5423:00;5708:\
    \x3b5709:;5710:;5708:100;5711:;5712:;5713:;5714:;5712:100;5715:;5716:;5717:;5715:100;5718:\
    \x3b5719:;5720:;5721:;5722:;5720:100;5666:100;5664:100;5665:100;5663:100;5667:100;5669:100\
    \x3b5670:100;5671:100;5668:100;5675:100;5673:100;5674:100;5672:100;5676:100;5677:100;5679:\
    100;5680:100;5681:100;5678:100;5723:;5724:;5725:;5723:100;5726:;5727:;5728:;5729:;5730:;57\
    27:100;5731:;5732:;5733:;5731:100;5734:;5735:;5736:;5737:;5738:;5739:;5736:100"
/-- The recorded number of reversed routes for row 117. -/
def RouteRow117Reversals : ℕ :=
    (certificateNumeral% "141346686786460925346765075619684108175652864030101048605204814208350\
    28991")

/-- The route validity condition for a column of row 117. -/
abbrev RouteRow117Check (j : Fin 302) : Prop :=
  let route := (RouteRow117[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow117Reversals j.val == 1)
    (117, 0 + j.val) = true

theorem RouteRow117OK : ∀ j : Fin 302, RouteRow117Check j :=
  Scan338345.checkRow (w := 302) RouteRow117 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow117Reversals j == 1)
    (117, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 120. -/
def RouteRow120 : Array (Route 2) := doubleRoutes% "75:;123:10;123:0;75:00;267:;295:0;400:;593:;44\
    8:10;641:10;448:0;641:0;400:00;593:00;751:;841:;961:;869:0;989:0;1083:;1266:;1485:;1753:;1485:\
    1;1753:1;1980:;2149:;2315:;2478:;2638:;2795:;2949:;3100:;3273:;3273:1;3471:;3612:;3750:;3885:;\
    4017:;1542:10;1808:10;1131:10;1313:10;2024:10;2192:10;1542:000;1808:000;2834:10;2987:10;2357:1\
    0;2519:10;2678:10;3318:10;3137:10;3506:10;3318:000;3646:10;4048:10;3783:10;3917:10;4164:;4202:\
    10;4358:;4396:10;4544:;4722:;4582:10;4760:10;4892:;4930:10;5054:;5092:10;5206:;5283:;5425:;532\
    1:10;5463:10;1542:0;1808:0;2024:0;2192:0;1131:0;1313:0;1542:01;1808:01;2834:0;2987:0;2357:0;25\
    19:0;2678:0;3318:0;3506:0;3137:0;3318:01;3646:0;4048:0;3783:0;3917:0;4164:1;4358:1;4202:0;4396\
    :0;4544:1;4722:1;4582:0;4760:0;4892:1;5054:1;4930:0;5092:0;5206:1;5283:1;5425:1;5321:0;5463:0;\
    5558:;5651:;5651:1;5558:00;5740:;5741:;5742:;5742:1;5743:;5744:;5744:1;5743:00;5745:;5746:;574\
    7:;5748:;5748:1;5749:;5750:;5750:1;5751:;5752:;5753:;5754:;5755:;5755:1;5756:;5757:;5757:1;575\
    8:;5759:;5760:;5761:;5762:;5763:;5763:1;1980:00;2149:00;1485:100;1753:100;1485:00;1753:00;1083\
    :00;1266:00;2315:00;2478:00;2795:00;2949:00;2638:00;3471:00;3273:100;3273:00;3100:00;3612:00;3\
    750:00;4017:00;3885:00;5685:0;5588:10;5588:0;5685:01;5764:;5765:;5766:;5765:00;5767:;5768:;576\
    8:1;5767:00;5769:;5770:;5771:;5772:;5771:00;4396:000;4202:000;4358:100;4164:100;4544:100;4582:\
    000;4760:000;4722:100;5092:000;4930:000;5054:100;4892:100;5206:100;5283:100;5321:000;5463:000;\
    5425:100;5773:;5774:;5775:;5773:100;5776:;5777:;5778:;5779:;5777:100;5780:;5781:;5782:;5780:10\
    0;5783:;5784:;5785:;5786:;5787:;5785:100;4396:01;4358:00;4202:01;4164:00;4544:00;4582:01;4760:\
    01;4722:00;5092:01;5054:00;4930:01;4892:00;5206:00;5283:00;5321:01;5463:01;5425:00;5773:1;5775\
    :1;5774:1;5773:00;5776:1;5777:1;5778:1;5779:1;5777:00;5780:1;5782:1;5781:1;5780:00;5783:1;5784\
    :1;5785:1;5786:1;5787:1;5785:00;5751:00;5750:100;5750:00;5749:00;5752:00;5754:00;5755:100;5755\
    :00;5753:00;5758:00;5757:100;5757:00;5756:00;5759:00;5760:00;5762:00;5763:100;5763:00;5761:00;\
    5788:;5789:;5789:1;5788:00;5790:;5791:;5792:;5793:;5793:1;5791:00;5794:;5795:;5795:1;5794:00;5\
    796:;5797:;5798:;5799:;5800:;5800:1;5798:00"
/-- The recorded number of reversed routes for row 120. -/
def RouteRow120Reversals : ℕ :=
    (certificateNumeral% "141346686786460925346884801833814255747696714875790601033564304678322\
    17599")

/-- The route validity condition for a column of row 120. -/
abbrev RouteRow120Check (j : Fin 302) : Prop :=
  let route := (RouteRow120[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow120Reversals j.val == 1)
    (120, 0 + j.val) = true

theorem RouteRow120OK : ∀ j : Fin 302, RouteRow120Check j :=
  Scan338345.checkRow (w := 302) RouteRow120 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow120Reversals j == 1)
    (120, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 121. -/
def RouteRow121 : Array (Route 2) := doubleRoutes% "76:;121:10;121:0;76:00;268:;293:0;401:;594\
    :;446:10;639:10;446:0;639:0;401:00;594:00;752:;842:;962:;867:0;987:0;1084:;1267:;1486:;175\
    4:;1486:1;1754:1;1981:;2150:;2316:;2479:;2639:;2796:;2950:;3101:;3274:;3274:1;3472:;3613:;\
    3751:;3886:;4018:;1540:10;1806:10;1129:10;1311:10;2022:10;2190:10;1540:000;1806:000;2832:1\
    0;2985:10;2355:10;2517:10;2676:10;3316:10;3135:10;3504:10;3316:000;3644:10;4046:10;3781:10\
    \x3b3915:10;4165:;4200:10;4359:;4394:10;4545:;4723:;4580:10;4758:10;4893:;4928:10;5055:;50\
    90:10;5207:;5284:;5426:;5319:10;5461:10;1540:0;1806:0;2022:0;2190:0;1129:0;1311:0;1540:01;\
    1806:01;2832:0;2985:0;2355:0;2517:0;2676:0;3316:0;3504:0;3135:0;3316:01;3644:0;4046:0;3781\
    :0;3915:0;4165:1;4359:1;4200:0;4394:0;4545:1;4723:1;4580:0;4758:0;4893:1;5055:1;4928:0;509\
    0:0;5207:1;5284:1;5426:1;5319:0;5461:0;5559:;5652:;5652:1;5559:00;5741:;5801:;5802:;5802:1\
    \x3b5803:;5804:;5804:1;5803:00;5805:;5806:;5807:;5808:;5808:1;5809:;5810:;5810:1;5811:;581\
    2:;5813:;5814:;5815:;5815:1;5816:;5817:;5817:1;5818:;5819:;5820:;5821:;5822:;5823:;5823:1;\
    1981:00;2150:00;1486:100;1754:100;1486:00;1754:00;1084:00;1267:00;2316:00;2479:00;2796:00;\
    2950:00;2639:00;3472:00;3274:100;3274:00;3101:00;3613:00;3751:00;4018:00;3886:00;5683:0;55\
    86:10;5586:0;5683:01;5824:;5825:;5764:0;5825:00;5826:;5827:;5827:1;5826:00;5828:;5829:;583\
    0:;5831:;5830:00;4394:000;4200:000;4359:100;4165:100;4545:100;4580:000;4758:000;4723:100;5\
    090:000;4928:000;5055:100;4893:100;5207:100;5284:100;5319:000;5461:000;5426:100;5832:;5833\
    :;5834:;5832:100;5835:;5836:;5837:;5838:;5836:100;5839:;5840:;5841:;5839:100;5842:;5843:;5\
    844:;5845:;5846:;5844:100;4394:01;4359:00;4200:01;4165:00;4545:00;4580:01;4758:01;4723:00;\
    5090:01;5055:00;4928:01;4893:00;5207:00;5284:00;5319:01;5461:01;5426:00;5832:1;5834:1;5833\
    :1;5832:00;5835:1;5836:1;5837:1;5838:1;5836:00;5839:1;5841:1;5840:1;5839:00;5842:1;5843:1;\
    5844:1;5845:1;5846:1;5844:00;5811:00;5810:100;5810:00;5809:00;5812:00;5814:00;5815:100;581\
    5:00;5813:00;5818:00;5817:100;5817:00;5816:00;5819:00;5820:00;5822:00;5823:100;5823:00;582\
    1:00;5847:;5848:;5848:1;5847:00;5849:;5850:;5851:;5852:;5852:1;5850:00;5853:;5854:;5854:1;\
    5853:00;5855:;5856:;5857:;5858:;5859:;5859:1;5857:00"
/-- The recorded number of reversed routes for row 121. -/
def RouteRow121Reversals : ℕ :=
    (certificateNumeral% "141346686786460925354547279538143700052780729969391305680696070892043\
    63263")

/-- The route validity condition for a column of row 121. -/
abbrev RouteRow121Check (j : Fin 302) : Prop :=
  let route := (RouteRow121[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow121Reversals j.val == 1)
    (121, 0 + j.val) = true

theorem RouteRow121OK : ∀ j : Fin 302, RouteRow121Check j :=
  Scan338345.checkRow (w := 302) RouteRow121 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow121Reversals j == 1)
    (121, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 122. -/
def RouteRow122 : Array (Route 2) := doubleRoutes% "77:;122:10;124:0;77:100;269:;294:10;402:;5\
    95:;447:10;640:10;449:0;642:0;402:100;595:100;753:;843:;963:;868:10;988:10;1085:;1268:;148\
    7:;1755:;1488:1;1756:1;1982:;2151:;2317:;2480:;2640:;2797:;2951:;3102:;3275:;3276:1;3473:;\
    3614:;3752:;3887:;4019:;1541:10;1807:10;1130:10;1312:10;2023:10;2191:10;1541:000;1807:000;\
    2833:10;2986:10;2356:10;2518:10;2677:10;3317:10;3136:10;3505:10;3317:000;3645:10;4047:10;3\
    782:10;3916:10;4166:;4201:10;4360:;4395:10;4546:;4724:;4581:10;4759:10;4894:;4929:10;5056:\
    \x3b5091:10;5208:;5285:;5427:;5320:10;5462:10;1543:0;1809:0;2025:0;2193:0;1132:0;1314:0;15\
    43:01;1809:01;2835:0;2988:0;2358:0;2520:0;2679:0;3319:0;3507:0;3138:0;3319:01;3647:0;4049:\
    0;3784:0;3918:0;4167:1;4361:1;4203:0;4397:0;4547:1;4725:1;4583:0;4761:0;4895:1;5057:1;4931\
    :0;5093:0;5209:1;5286:1;5428:1;5322:0;5464:0;5560:;5653:;5654:1;5560:100;5742:;5802:;5860:\
    \x3b5861:;5862:;5863:;5864:;5862:100;5865:;5866:;5867:;5868:;5869:;5870:;5871:;5872:;5873:\
    \x3b5874:;5875:;5876:;5877:;5878:;5879:;5880:;5881:;5882:;5883:;5884:;5885:;5886:;5887:;58\
    88:;1982:100;2151:100;1487:100;1755:100;1488:00;1756:00;1085:100;1268:100;2317:100;2480:10\
    0;2797:100;2951:100;2640:100;3473:100;3275:100;3276:00;3102:100;3614:100;3752:100;4019:100\
    \x3b3887:100;5684:10;5587:10;5589:0;5684:000;5825:10;5889:;5765:10;5889:000;5890:;5891:;58\
    92:;5890:100;5893:;5894:;5895:;5896:;5895:100;4395:000;4201:000;4360:100;4166:100;4546:100\
    \x3b4581:000;4759:000;4724:100;5091:000;4929:000;5056:100;4894:100;5208:100;5285:100;5320:\
    000;5462:000;5427:100;5897:;5898:;5899:;5897:100;5900:;5901:;5902:;5903:;5901:100;5904:;59\
    05:;5906:;5904:100;5907:;5908:;5909:;5910:;5911:;5909:100;4397:01;4361:00;4203:01;4167:00;\
    4547:00;4583:01;4761:01;4725:00;5093:01;5057:00;4931:01;4895:00;5209:00;5286:00;5322:01;54\
    64:01;5428:00;5912:;5913:;5914:;5912:100;5915:;5916:;5917:;5918:;5916:100;5919:;5920:;5921\
    :;5919:100;5922:;5923:;5924:;5925:;5926:;5924:100;5873:100;5871:100;5872:100;5870:100;5874\
    :100;5876:100;5877:100;5878:100;5875:100;5882:100;5880:100;5881:100;5879:100;5883:100;5884\
    :100;5886:100;5887:100;5888:100;5885:100;5927:;5928:;5929:;5927:100;5930:;5931:;5932:;5933\
    :;5934:;5931:100;5935:;5936:;5937:;5935:100;5938:;5939:;5940:;5941:;5942:;5943:;5940:100"
/-- The recorded number of reversed routes for row 122. -/
def RouteRow122Reversals : ℕ :=
    (certificateNumeral% "141346686786460925371787854372884949735896693940530601454483027222216\
    04863")

/-- The route validity condition for a column of row 122. -/
abbrev RouteRow122Check (j : Fin 302) : Prop :=
  let route := (RouteRow122[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow122Reversals j.val == 1)
    (122, 0 + j.val) = true

theorem RouteRow122OK : ∀ j : Fin 302, RouteRow122Check j :=
  Scan338345.checkRow (w := 302) RouteRow122 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow122Reversals j == 1)
    (122, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 124. -/
def RouteRow124 : Array (Route 2) := doubleRoutes% "78:;126:10;126:0;80:00;270:;297:0;403:;596\
    :;451:10;644:10;451:0;644:0;405:00;598:00;754:;844:;964:;871:0;991:0;1086:;1269:;1489:;175\
    7:;1489:1;1757:1;1983:;2152:;2318:;2481:;2641:;2798:;2952:;3103:;3277:;3277:1;3474:;3615:;\
    3753:;3888:;4020:;1545:10;1811:10;1134:10;1316:10;2027:10;2195:10;1546:000;1812:000;2837:1\
    0;2990:10;2360:10;2522:10;2681:10;3321:10;3140:10;3509:10;3322:000;3649:10;4051:10;3786:10\
    \x3b3920:10;4168:;4205:10;4362:;4399:10;4548:;4726:;4585:10;4763:10;4896:;4933:10;5058:;50\
    95:10;5210:;5287:;5429:;5324:10;5466:10;1545:0;1811:0;2027:0;2195:0;1134:0;1316:0;1546:01;\
    1812:01;2837:0;2990:0;2360:0;2522:0;2681:0;3321:0;3509:0;3140:0;3322:01;3649:0;4051:0;3786\
    :0;3920:0;4168:1;4362:1;4205:0;4399:0;4548:1;4726:1;4585:0;4763:0;4896:1;5058:1;4933:0;509\
    5:0;5210:1;5287:1;5429:1;5324:0;5466:0;5561:;5655:;5655:1;5563:00;5743:;5803:;5862:;5862:1\
    \x3b5944:;5945:;5945:1;5946:;5947:;5948:;5949:;5950:;5950:1;5951:;5952:;5952:1;5953:;5954:\
    \x3b5955:;5956:;5957:;5957:1;5958:;5959:;5959:1;5960:;5961:;5962:;5963:;5964:;5965:;5965:1\
    \x3b1985:00;2154:00;1492:100;1760:100;1492:00;1760:00;1088:00;1271:00;2320:00;2483:00;2800\
    :00;2954:00;2643:00;3476:00;3280:100;3280:00;3105:00;3617:00;3755:00;4022:00;3890:00;5687:\
    0;5591:10;5591:0;5688:01;5827:0;5891:0;5768:0;5892:01;5966:;5967:;5967:0;5968:;5969:;5970:\
    \x3b5971:;5972:;5973:;4400:000;4206:000;4365:100;4171:100;4551:100;4586:000;4764:000;4729:\
    100;5096:000;4934:000;5061:100;4899:100;5213:100;5290:100;5325:000;5467:000;5432:100;5974:\
    \x3b5975:;5976:;5977:;5978:;5979:;5980:;5981:;5982:;5983:;5984:;5985:;5986:;5987:;5988:;59\
    89:;5990:;5991:;5992:;4400:01;4365:00;4206:01;4171:00;4551:00;4586:01;4764:01;4729:00;5096\
    :01;5061:00;4934:01;4899:00;5213:00;5290:00;5325:01;5467:01;5432:00;5974:1;5976:1;5975:1;5\
    977:1;5978:1;5979:1;5980:1;5981:1;5982:1;5983:1;5985:1;5984:1;5986:1;5987:1;5988:1;5989:1;\
    5990:1;5991:1;5992:1;5993:;5994:;5994:1;5995:;5996:;5997:;5998:;5998:1;5999:;6000:;6001:;6\
    001:1;6002:;6003:;6004:;6005:;6006:;6006:1;6007:;6008:;6009:;6009:1;6010:;6011:;6012:;6013\
    :;6014:;6014:1;6015:;6016:;6017:;6017:1;6018:;6019:;6020:;6021:;6022:;6023:;6023:1;6024:"
/-- The recorded number of reversed routes for row 124. -/
def RouteRow124Reversals : ℕ :=
    (certificateNumeral% "141346686786460925498218736494320780709967683174621013851485852036004\
    57727")

/-- The route validity condition for a column of row 124. -/
abbrev RouteRow124Check (j : Fin 302) : Prop :=
  let route := (RouteRow124[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow124Reversals j.val == 1)
    (124, 0 + j.val) = true

theorem RouteRow124OK : ∀ j : Fin 302, RouteRow124Check j :=
  Scan338345.checkRow (w := 302) RouteRow124 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow124Reversals j == 1)
    (124, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 125. -/
def RouteRow125 : Array (Route 2) := doubleRoutes% "79:;125:10;127:0;79:100;271:;296:10;404:;5\
    97:;450:10;643:10;452:0;645:0;404:100;597:100;755:;845:;965:;870:10;990:10;1087:;1270:;149\
    0:;1758:;1491:1;1759:1;1984:;2153:;2319:;2482:;2642:;2799:;2953:;3104:;3278:;3279:1;3475:;\
    3616:;3754:;3889:;4021:;1544:10;1810:10;1133:10;1315:10;2026:10;2194:10;1544:000;1810:000;\
    2836:10;2989:10;2359:10;2521:10;2680:10;3320:10;3139:10;3508:10;3320:000;3648:10;4050:10;3\
    785:10;3919:10;4169:;4204:10;4363:;4398:10;4549:;4727:;4584:10;4762:10;4897:;4932:10;5059:\
    \x3b5094:10;5211:;5288:;5430:;5323:10;5465:10;1547:0;1813:0;2028:0;2196:0;1135:0;1317:0;15\
    47:01;1813:01;2838:0;2991:0;2361:0;2523:0;2682:0;3323:0;3510:0;3141:0;3323:01;3650:0;4052:\
    0;3787:0;3921:0;4170:1;4364:1;4207:0;4401:0;4550:1;4728:1;4587:0;4765:0;4898:1;5060:1;4935\
    :0;5097:0;5212:1;5289:1;5431:1;5326:0;5468:0;5562:;5656:;5657:1;5562:100;5744:;5804:;5863:\
    \x3b5864:1;5945:;6025:;6026:;5945:100;6027:;6028:;6029:;6030:;6031:;6032:;6033:;6034:;6035\
    :;6036:;6037:;6038:;6039:;6040:;6041:;6042:;6043:;6044:;6045:;6046:;6047:;6048:;6049:;6050\
    :;1984:100;2153:100;1490:100;1758:100;1491:00;1759:00;1087:100;1270:100;2319:100;2482:100;\
    2799:100;2953:100;2642:100;3475:100;3278:100;3279:00;3104:100;3616:100;3754:100;4021:100;3\
    889:100;5686:10;5590:10;5592:0;5686:000;5826:10;5890:10;5767:10;5890:000;6051:;5966:10;596\
    8:0;6051:000;6052:;6053:;6054:;6055:;6054:100;4398:000;4204:000;4363:100;4169:100;4549:100\
    \x3b4584:000;4762:000;4727:100;5094:000;4932:000;5059:100;4897:100;5211:100;5288:100;5323:\
    000;5465:000;5430:100;6056:;6057:;6058:;6056:100;6059:;6060:;6061:;6062:;6060:100;6063:;60\
    64:;6065:;6063:100;6066:;6067:;6068:;6069:;6070:;6068:100;4401:01;4364:00;4207:01;4170:00;\
    4550:00;4587:01;4765:01;4728:00;5097:01;5060:00;4935:01;4898:00;5212:00;5289:00;5326:01;54\
    68:01;5431:00;6071:;6072:;6073:;6071:100;6074:;6075:;6076:;6077:;6075:100;6078:;6079:;6080\
    :;6078:100;6081:;6082:;6083:;6084:;6085:;6083:100;6035:100;6033:100;6034:100;6032:100;6036\
    :100;6038:100;6039:100;6040:100;6037:100;6044:100;6042:100;6043:100;6041:100;6045:100;6046\
    :100;6048:100;6049:100;6050:100;6047:100;6086:;6087:;6088:;6086:100;6089:;6090:;6091:;6092\
    :;6093:;6090:100;6094:;6095:;6096:;6094:100;6097:;6098:;6099:;6100:;6101:;6102:;6099:100"
/-- The recorded number of reversed routes for row 125. -/
def RouteRow125Reversals : ℕ :=
    (certificateNumeral% "141346686786460925804717844667498554295725402534961707556715843276421\
    20191")

/-- The route validity condition for a column of row 125. -/
abbrev RouteRow125Check (j : Fin 302) : Prop :=
  let route := (RouteRow125[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow125Reversals j.val == 1)
    (125, 0 + j.val) = true

theorem RouteRow125OK : ∀ j : Fin 302, RouteRow125Check j :=
  Scan338345.checkRow (w := 302) RouteRow125 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow125Reversals j == 1)
    (125, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 128. -/
def RouteRow128 : Array (Route 2) := doubleRoutes% "81:;128:10;128:0;81:00;272:;298:0;406:;599\
    :;453:10;646:10;453:0;646:0;406:00;599:00;756:;846:;966:;872:0;992:0;1089:;1272:;1493:;176\
    1:;1493:1;1761:1;1986:;2155:;2321:;2484:;2644:;2801:;2955:;3106:;3281:;3281:1;3477:;3618:;\
    3756:;3891:;4023:;1548:10;1814:10;1136:10;1318:10;2029:10;2197:10;1548:000;1814:000;2839:1\
    0;2992:10;2362:10;2524:10;2683:10;3324:10;3142:10;3511:10;3324:000;3651:10;4053:10;3788:10\
    \x3b3922:10;4172:;4208:10;4366:;4402:10;4552:;4730:;4588:10;4766:10;4900:;4936:10;5062:;50\
    98:10;5214:;5291:;5433:;5327:10;5469:10;1548:0;1814:0;2029:0;2197:0;1136:0;1318:0;1548:01;\
    1814:01;2839:0;2992:0;2362:0;2524:0;2683:0;3324:0;3511:0;3142:0;3324:01;3651:0;4053:0;3788\
    :0;3922:0;4172:1;4366:1;4208:0;4402:0;4552:1;4730:1;4588:0;4766:0;4900:1;5062:1;4936:0;509\
    8:0;5214:1;5291:1;5433:1;5327:0;5469:0;5564:;5658:;5658:1;5564:00;5745:;5805:;5865:;5865:1\
    \x3b5947:;6027:;6027:1;5947:00;6103:;6104:;6105:;6106:;6106:1;6107:;6108:;6108:1;6109:;611\
    0:;6111:;6112:;6113:;6113:1;6114:;6115:;6115:1;6116:;6117:;6118:;6119:;6120:;6121:;6121:1;\
    1986:00;2155:00;1493:100;1761:100;1493:00;1761:00;1089:00;1272:00;2321:00;2484:00;2801:00;\
    2955:00;2644:00;3477:00;3281:100;3281:00;3106:00;3618:00;3756:00;4023:00;3891:00;5689:0;55\
    93:10;5593:0;5689:01;5828:0;5893:0;5769:0;5893:01;6052:0;5969:10;5969:0;6052:01;6122:;6123\
    :;6124:;6125:;6124:00;4402:000;4208:000;4366:100;4172:100;4552:100;4588:000;4766:000;4730:\
    100;5098:000;4936:000;5062:100;4900:100;5214:100;5291:100;5327:000;5469:000;5433:100;6126:\
    \x3b6127:;6128:;6126:100;6129:;6130:;6131:;6132:;6130:100;6133:;6134:;6135:;6133:100;6136:\
    \x3b6137:;6138:;6139:;6140:;6138:100;4402:01;4366:00;4208:01;4172:00;4552:00;4588:01;4766:\
    01;4730:00;5098:01;5062:00;4936:01;4900:00;5214:00;5291:00;5327:01;5469:01;5433:00;6126:1;\
    6128:1;6127:1;6126:00;6129:1;6130:1;6131:1;6132:1;6130:00;6133:1;6135:1;6134:1;6133:00;613\
    6:1;6137:1;6138:1;6139:1;6140:1;6138:00;6109:00;6108:100;6108:00;6107:00;6110:00;6112:00;6\
    113:100;6113:00;6111:00;6116:00;6115:100;6115:00;6114:00;6117:00;6118:00;6120:00;6121:100;\
    6121:00;6119:00;6141:;6142:;6142:1;6141:00;6143:;6144:;6145:;6146:;6146:1;6144:00;6147:;61\
    48:;6148:1;6147:00;6149:;6150:;6151:;6152:;6153:;6153:1;6151:00"
/-- The recorded number of reversed routes for row 128. -/
def RouteRow128Reversals : ℕ :=
    (certificateNumeral% "141346686786460925835367755484816332738951219031487129216745403589224\
    03839")

/-- The route validity condition for a column of row 128. -/
abbrev RouteRow128Check (j : Fin 302) : Prop :=
  let route := (RouteRow128[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow128Reversals j.val == 1)
    (128, 0 + j.val) = true

theorem RouteRow128OK : ∀ j : Fin 302, RouteRow128Check j :=
  Scan338345.checkRow (w := 302) RouteRow128 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow128Reversals j == 1)
    (128, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 129. -/
def RouteRow129 : Array (Route 2) := doubleRoutes% "82:;131:10;131:0;82:00;273:;301:0;407:;600:;45\
    6:10;649:10;456:0;649:0;407:00;600:00;757:;847:;967:;875:0;995:0;1090:;1273:;1494:;1762:;1494:\
    1;1762:1;1987:;2156:;2322:;2485:;2645:;2802:;2956:;3107:;3282:;3282:1;3478:;3619:;3757:;3892:;\
    4024:;1551:10;1817:10;1139:10;1321:10;2032:10;2200:10;1551:000;1817:000;2842:10;2995:10;2365:1\
    0;2527:10;2686:10;3327:10;3145:10;3514:10;3327:000;3654:10;4056:10;3791:10;3925:10;4173:;4211:\
    10;4367:;4405:10;4553:;4731:;4591:10;4769:10;4901:;4939:10;5063:;5101:10;5215:;5292:;5434:;533\
    0:10;5472:10;1551:0;1817:0;2032:0;2200:0;1139:0;1321:0;1551:01;1817:01;2842:0;2995:0;2365:0;25\
    27:0;2686:0;3327:0;3514:0;3145:0;3327:01;3654:0;4056:0;3791:0;3925:0;4173:1;4367:1;4211:0;4405\
    :0;4553:1;4731:1;4591:0;4769:0;4901:1;5063:1;4939:0;5101:0;5215:1;5292:1;5434:1;5330:0;5472:0;\
    5565:;5659:;5659:1;5565:00;5746:;5806:;5866:;5866:1;5948:;6028:;6028:1;5948:00;6104:;6154:;615\
    5:;6156:;6156:1;6157:;6158:;6158:1;6159:;6160:;6161:;6162:;6163:;6163:1;6164:;6165:;6165:1;616\
    6:;6167:;6168:;6169:;6170:;6171:;6171:1;1987:00;2156:00;1494:100;1762:100;1494:00;1762:00;1090\
    :00;1273:00;2322:00;2485:00;2802:00;2956:00;2645:00;3478:00;3282:100;3282:00;3107:00;3619:00;3\
    757:00;4024:00;3892:00;5692:0;5596:10;5596:0;5692:01;5831:0;5896:0;5772:0;5896:01;6055:0;5972:\
    10;5972:0;6055:01;6125:0;6172:;6173:;6174:;6173:00;4405:000;4211:000;4367:100;4173:100;4553:10\
    0;4591:000;4769:000;4731:100;5101:000;4939:000;5063:100;4901:100;5215:100;5292:100;5330:000;54\
    72:000;5434:100;6175:;6176:;6177:;6175:100;6178:;6179:;6180:;6181:;6179:100;6182:;6183:;6184:;\
    6182:100;6185:;6186:;6187:;6188:;6189:;6187:100;4405:01;4367:00;4211:01;4173:00;4553:00;4591:0\
    1;4769:01;4731:00;5101:01;5063:00;4939:01;4901:00;5215:00;5292:00;5330:01;5472:01;5434:00;6175\
    :1;6177:1;6176:1;6175:00;6178:1;6179:1;6180:1;6181:1;6179:00;6182:1;6184:1;6183:1;6182:00;6185\
    :1;6186:1;6187:1;6188:1;6189:1;6187:00;6159:00;6158:100;6158:00;6157:00;6160:00;6162:00;6163:1\
    00;6163:00;6161:00;6166:00;6165:100;6165:00;6164:00;6167:00;6168:00;6170:00;6171:100;6171:00;6\
    169:00;6190:;6191:;6191:1;6190:00;6192:;6193:;6194:;6195:;6195:1;6193:00;6196:;6197:;6197:1;61\
    96:00;6198:;6199:;6200:;6201:;6202:;6202:1;6200:00"
/-- The recorded number of reversed routes for row 129. -/
def RouteRow129Reversals : ℕ :=
    (certificateNumeral% "141346686786460926325766328561900770816445936928970702608487997005658\
    84927")

/-- The route validity condition for a column of row 129. -/
abbrev RouteRow129Check (j : Fin 302) : Prop :=
  let route := (RouteRow129[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow129Reversals j.val == 1)
    (129, 0 + j.val) = true

theorem RouteRow129OK : ∀ j : Fin 302, RouteRow129Check j :=
  Scan338345.checkRow (w := 302) RouteRow129 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow129Reversals j == 1)
    (129, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 130. -/
def RouteRow130 : Array (Route 2) := doubleRoutes% "83:;129:10;129:0;83:00;274:;299:0;408:;601\
    :;454:10;647:10;454:0;647:0;408:00;601:00;758:;848:;968:;873:0;993:0;1091:;1274:;1495:;176\
    3:;1495:1;1763:1;1988:;2157:;2323:;2486:;2646:;2803:;2957:;3108:;3283:;3283:1;3479:;3620:;\
    3758:;3893:;4025:;1549:10;1815:10;1137:10;1319:10;2030:10;2198:10;1549:000;1815:000;2840:1\
    0;2993:10;2363:10;2525:10;2684:10;3325:10;3143:10;3512:10;3325:000;3652:10;4054:10;3789:10\
    \x3b3923:10;4174:;4209:10;4368:;4403:10;4554:;4732:;4589:10;4767:10;4902:;4937:10;5064:;50\
    99:10;5216:;5293:;5435:;5328:10;5470:10;1549:0;1815:0;2030:0;2198:0;1137:0;1319:0;1549:01;\
    1815:01;2840:0;2993:0;2363:0;2525:0;2684:0;3325:0;3512:0;3143:0;3325:01;3652:0;4054:0;3789\
    :0;3923:0;4174:1;4368:1;4209:0;4403:0;4554:1;4732:1;4589:0;4767:0;4902:1;5064:1;4937:0;509\
    9:0;5216:1;5293:1;5435:1;5328:0;5470:0;5566:;5660:;5660:1;5566:00;5747:;5807:;5867:;5867:1\
    \x3b5949:;6029:;6029:1;5949:00;6105:;6155:;6203:;6204:;6204:1;6205:;6206:;6206:1;6207:;620\
    8:;6209:;6210:;6211:;6211:1;6212:;6213:;6213:1;6214:;6215:;6216:;6217:;6218:;6219:;6219:1;\
    1988:00;2157:00;1495:100;1763:100;1495:00;1763:00;1091:00;1274:00;2323:00;2486:00;2803:00;\
    2957:00;2646:00;3479:00;3283:100;3283:00;3108:00;3620:00;3758:00;4025:00;3893:00;5690:0;55\
    94:10;5594:0;5690:01;5829:0;5894:0;5770:0;5894:01;6053:0;5970:10;5970:0;6053:01;6123:0;622\
    0:;6221:;6172:0;6221:00;4403:000;4209:000;4368:100;4174:100;4554:100;4589:000;4767:000;473\
    2:100;5099:000;4937:000;5064:100;4902:100;5216:100;5293:100;5328:000;5470:000;5435:100;622\
    2:;6223:;6224:;6222:100;6225:;6226:;6227:;6228:;6226:100;6229:;6230:;6231:;6229:100;6232:;\
    6233:;6234:;6235:;6236:;6234:100;4403:01;4368:00;4209:01;4174:00;4554:00;4589:01;4767:01;4\
    732:00;5099:01;5064:00;4937:01;4902:00;5216:00;5293:00;5328:01;5470:01;5435:00;6222:1;6224\
    :1;6223:1;6222:00;6225:1;6226:1;6227:1;6228:1;6226:00;6229:1;6231:1;6230:1;6229:00;6232:1;\
    6233:1;6234:1;6235:1;6236:1;6234:00;6207:00;6206:100;6206:00;6205:00;6208:00;6210:00;6211:\
    100;6211:00;6209:00;6214:00;6213:100;6213:00;6212:00;6215:00;6216:00;6218:00;6219:100;6219\
    :00;6217:00;6237:;6238:;6238:1;6237:00;6239:;6240:;6241:;6242:;6242:1;6240:00;6243:;6244:;\
    6244:1;6243:00;6245:;6246:;6247:;6248:;6249:;6249:1;6247:00"
/-- The recorded number of reversed routes for row 130. -/
def RouteRow130Reversals : ℕ :=
    (certificateNumeral% "141346686786460930248954913178576255019461664852531481939952298431044\
    64895")

/-- The route validity condition for a column of row 130. -/
abbrev RouteRow130Check (j : Fin 302) : Prop :=
  let route := (RouteRow130[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow130Reversals j.val == 1)
    (130, 0 + j.val) = true

theorem RouteRow130OK : ∀ j : Fin 302, RouteRow130Check j :=
  Scan338345.checkRow (w := 302) RouteRow130 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow130Reversals j == 1)
    (130, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 131. -/
def RouteRow131 : Array (Route 2) := doubleRoutes% "84:;130:10;132:0;84:100;275:;300:10;409:;6\
    02:;455:10;648:10;457:0;650:0;409:100;602:100;759:;849:;969:;874:10;994:10;1092:;1275:;149\
    6:;1764:;1497:1;1765:1;1989:;2158:;2324:;2487:;2647:;2804:;2958:;3109:;3284:;3285:1;3480:;\
    3621:;3759:;3894:;4026:;1550:10;1816:10;1138:10;1320:10;2031:10;2199:10;1550:000;1816:000;\
    2841:10;2994:10;2364:10;2526:10;2685:10;3326:10;3144:10;3513:10;3326:000;3653:10;4055:10;3\
    790:10;3924:10;4175:;4210:10;4369:;4404:10;4555:;4733:;4590:10;4768:10;4903:;4938:10;5065:\
    \x3b5100:10;5217:;5294:;5436:;5329:10;5471:10;1552:0;1818:0;2033:0;2201:0;1140:0;1322:0;15\
    52:01;1818:01;2843:0;2996:0;2366:0;2528:0;2687:0;3328:0;3515:0;3146:0;3328:01;3655:0;4057:\
    0;3792:0;3926:0;4176:1;4370:1;4212:0;4406:0;4556:1;4734:1;4592:0;4770:0;4904:1;5066:1;4940\
    :0;5102:0;5218:1;5295:1;5437:1;5331:0;5473:0;5567:;5661:;5662:1;5567:100;5748:;5808:;5868:\
    \x3b5869:1;5950:;6030:;6031:1;5950:100;6106:;6156:;6204:;6250:;6251:;6252:;6253:;6254:;625\
    5:;6256:;6257:;6258:;6259:;6260:;6261:;6262:;6263:;6264:;6265:;6266:;6267:;6268:;6269:;627\
    0:;1989:100;2158:100;1496:100;1764:100;1497:00;1765:00;1092:100;1275:100;2324:100;2487:100\
    \x3b2804:100;2958:100;2647:100;3480:100;3284:100;3285:00;3109:100;3621:100;3759:100;4026:1\
    00;3894:100;5691:10;5595:10;5597:0;5691:000;5830:10;5895:10;5771:10;5895:000;6054:10;5971:\
    10;5973:0;6054:000;6124:10;6221:10;6271:;6173:10;6271:000;4404:000;4210:000;4369:100;4175:\
    100;4555:100;4590:000;4768:000;4733:100;5100:000;4938:000;5065:100;4903:100;5217:100;5294:\
    100;5329:000;5471:000;5436:100;6272:;6273:;6274:;6272:100;6275:;6276:;6277:;6278:;6276:100\
    \x3b6279:;6280:;6281:;6279:100;6282:;6283:;6284:;6285:;6286:;6284:100;4406:01;4370:00;4212\
    :01;4176:00;4556:00;4592:01;4770:01;4734:00;5102:01;5066:00;4940:01;4904:00;5218:00;5295:0\
    0;5331:01;5473:01;5437:00;6287:;6288:;6289:;6287:100;6290:;6291:;6292:;6293:;6291:100;6294\
    :;6295:;6296:;6294:100;6297:;6298:;6299:;6300:;6301:;6299:100;6255:100;6253:100;6254:100;6\
    252:100;6256:100;6258:100;6259:100;6260:100;6257:100;6264:100;6262:100;6263:100;6261:100;6\
    265:100;6266:100;6268:100;6269:100;6270:100;6267:100;6302:;6303:;6304:;6302:100;6305:;6306\
    :;6307:;6308:;6309:;6306:100;6310:;6311:;6312:;6310:100;6313:;6314:;6315:;6316:;6317:;6318\
    :;6315:100"
/-- The recorded number of reversed routes for row 131. -/
def RouteRow131Reversals : ℕ :=
    (certificateNumeral% "141346686786460939076129228566096092774835218075850918118873939479321\
    64095")

/-- The route validity condition for a column of row 131. -/
abbrev RouteRow131Check (j : Fin 302) : Prop :=
  let route := (RouteRow131[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow131Reversals j.val == 1)
    (131, 0 + j.val) = true

theorem RouteRow131OK : ∀ j : Fin 302, RouteRow131Check j :=
  Scan338345.checkRow (w := 302) RouteRow131 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow131Reversals j == 1)
    (131, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 133. -/
def RouteRow133 : Array (Route 2) := doubleRoutes% "85:;151:10;151:0;171:00;276:;303:0;410:;60\
    3:;476:10;669:10;476:0;669:0;496:00;689:00;760:;850:;970:;877:0;997:0;1093:;1276:;1498:;17\
    66:;1498:1;1766:1;1990:;2159:;2325:;2488:;2648:;2805:;2959:;3110:;3286:;3286:1;3481:;3622:\
    \x3b3760:;3895:;4027:;1571:10;1837:10;1159:10;1341:10;2052:10;2220:10;1608:000;1874:000;28\
    62:10;3015:10;2385:10;2547:10;2706:10;3347:10;3165:10;3534:10;3384:000;3674:10;4076:10;381\
    1:10;3945:10;4177:;4230:10;4371:;4422:10;4557:;4735:;4606:10;4782:10;4905:;4950:10;5067:;5\
    110:10;5219:;5296:;5438:;5336:10;5476:10;1571:0;1837:0;2052:0;2220:0;1159:0;1341:0;1608:01\
    \x3b1874:01;2862:0;3015:0;2385:0;2547:0;2706:0;3347:0;3534:0;3165:0;3384:01;3674:0;4076:0;\
    3811:0;3945:0;4177:1;4371:1;4230:0;4422:0;4557:1;4735:1;4606:0;4782:0;4905:1;5067:1;4950:0\
    \x3b5110:0;5219:1;5296:1;5438:1;5336:0;5476:0;5568:;5663:;5663:1;5619:00;5749:;5809:;5870:\
    \x3b5870:1;5951:;6032:;6032:1;5995:00;6107:;6157:;6205:;6252:;6252:1;6319:;6320:;6320:1;63\
    21:;6322:;6323:;6324:;6325:;6325:1;6326:;6327:;6327:1;6328:;6329:;6330:;6331:;6332:;6333:;\
    6333:1;2072:00;2240:00;1628:100;1894:100;1628:00;1894:00;1179:00;1361:00;2405:00;2567:00;2\
    882:00;3035:00;2726:00;3554:00;3404:100;3404:00;3185:00;3694:00;3831:00;4096:00;3965:00;56\
    94:0;5599:10;5599:0;5710:01;5833:0;5898:0;5774:0;5914:01;6057:0;5975:10;5975:0;6073:01;612\
    7:0;6223:0;6273:0;6176:0;6289:01;4457:000;4267:000;4477:100;4287:100;4659:100;4639:000;481\
    3:000;4833:100;5137:000;4979:000;5157:100;4999:100;5243:000;5380:100;5360:000;5498:000;551\
    8:100;6334:;6335:;6336:;6337:;6338:;6339:;6340:;6341:;6342:;6343:;6344:;6345:;6346:;6347:;\
    6348:;6349:;6350:;6351:;6352:;4457:01;4477:00;4267:01;4287:00;4659:00;4639:01;4813:01;4833\
    :00;5137:01;5157:00;4979:01;4999:00;5243:01;5380:00;5360:01;5498:01;5518:00;6334:1;6336:1;\
    6335:0;6337:1;6338:1;6339:1;6340:1;6341:1;6342:1;6343:1;6345:1;6344:1;6346:1;6347:1;6348:1\
    \x3b6349:1;6350:1;6351:1;6352:1;6353:;6354:;6354:1;6355:;6356:;6357:;6358:;6358:1;6359:;63\
    60:;6361:;6361:1;6362:;6363:;6364:;6365:;6366:;6366:1;6367:;6368:;6369:;6369:1;6370:;6371:\
    \x3b6372:;6373:;6374:;6374:1;6375:;6376:;6377:;6377:1;6378:;6379:;6380:;6381:;6382:;6383:;\
    6383:1;6384:"
/-- The recorded number of reversed routes for row 133. -/
def RouteRow133Reversals : ℕ :=
    (certificateNumeral% "706737747515543926504378721112167838206082320853675970959679783912341\
    50399")

/-- The route validity condition for a column of row 133. -/
abbrev RouteRow133Check (j : Fin 302) : Prop :=
  let route := (RouteRow133[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow133Reversals j.val == 1)
    (133, 0 + j.val) = true

theorem RouteRow133OK : ∀ j : Fin 302, RouteRow133Check j :=
  Scan338345.checkRow (w := 302) RouteRow133 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow133Reversals j == 1)
    (133, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 134. -/
def RouteRow134 : Array (Route 2) := doubleRoutes% "86:;150:10;153:0;170:100;277:;302:10;411:;\
    604:;475:10;668:10;478:0;671:0;495:100;688:100;761:;851:;971:;876:10;996:10;1094:;1277:;14\
    99:;1767:;1500:1;1768:1;1991:;2160:;2326:;2489:;2649:;2806:;2960:;3111:;3287:;3288:1;3482:\
    \x3b3623:;3761:;3896:;4028:;1570:10;1836:10;1158:10;1340:10;2051:10;2219:10;1606:000;1872:\
    000;2861:10;3014:10;2384:10;2546:10;2705:10;3346:10;3164:10;3533:10;3382:000;3673:10;4075:\
    10;3810:10;3944:10;4178:;4229:10;4372:;4421:10;4558:;4736:;4605:10;4781:10;4906:;4949:10;5\
    068:;5109:10;5220:;5297:;5439:;5335:10;5475:10;1573:0;1839:0;2054:0;2222:0;1161:0;1343:0;1\
    609:01;1875:01;2864:0;3017:0;2387:0;2549:0;2708:0;3349:0;3536:0;3167:0;3385:01;3676:0;4078\
    :0;3813:0;3947:0;4179:1;4373:1;4232:0;4424:0;4559:1;4737:1;4608:0;4784:0;4907:1;5069:1;495\
    2:0;5112:0;5221:1;5298:1;5440:1;5338:0;5478:0;5569:;5664:;5665:1;5618:100;5750:;5810:;5871\
    :;5872:1;5952:;6033:;6034:1;5994:100;6108:;6158:;6206:;6253:;6254:1;6320:;6385:;6386:;6387\
    :;6388:;6389:;6390:;6391:;6392:;6393:;6394:;6395:;6396:;6397:;6398:;6399:;6400:;6401:;6402\
    :;2071:100;2239:100;1626:100;1892:100;1627:00;1893:00;1178:100;1360:100;2404:100;2566:100;\
    2881:100;3034:100;2725:100;3553:100;3402:100;3403:00;3184:100;3693:100;3830:100;4095:100;3\
    964:100;5693:10;5598:10;5601:0;5708:000;5832:10;5897:10;5773:10;5912:000;6056:10;5974:10;5\
    977:0;6071:000;6126:10;6222:10;6272:10;6175:10;6287:000;4455:000;4265:000;4475:100;4285:10\
    0;4657:100;4637:000;4811:000;4831:100;5135:000;4977:000;5155:100;4997:100;5241:000;5378:10\
    0;5358:000;5496:000;5516:100;6403:;6334:10;6404:;6405:;6406:;6407:;6408:;6409:;6410:;6411:\
    \x3b6412:;6413:;6414:;6415:;6416:;6417:;6418:;6419:;6420:;4458:01;4476:00;4268:01;4286:00;\
    4658:00;4640:01;4814:01;4832:00;5138:01;5156:00;4980:01;4998:00;5244:01;5379:00;5361:01;54\
    99:01;5517:00;6405:0;6421:;6337:0;6422:;6423:;6424:;6425:;6426:;6427:;6428:;6429:;6430:;64\
    31:;6432:;6433:;6434:;6435:;6436:;6437:;6438:;6439:;6440:;6354:100;6441:;6442:;6443:;6444:\
    \x3b6445:;6446:;6447:;6448:;6449:;6450:;6451:;6452:;6453:;6454:;6455:;6456:;6457:;6458:;64\
    59:;6460:;6461:;6462:;6463:;6464:;6465:;6466:;6467:;6468:;6469:;6470:;6471:;6472:;6473:;64\
    74:;6475:;6476:"
/-- The recorded number of reversed routes for row 134. -/
def RouteRow134Reversals : ℕ :=
    (certificateNumeral% "592856344980571622497117707590018365197593640519903254372658383487123\
    06370674687")

/-- The route validity condition for a column of row 134. -/
abbrev RouteRow134Check (j : Fin 302) : Prop :=
  let route := (RouteRow134[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow134Reversals j.val == 1)
    (134, 0 + j.val) = true

theorem RouteRow134OK : ∀ j : Fin 302, RouteRow134Check j :=
  Scan338345.checkRow (w := 302) RouteRow134 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow134Reversals j == 1)
    (134, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 136. -/
def RouteRow136 : Array (Route 2) := doubleRoutes% "87:;152:10;152:0;169:00;278:;304:0;412:;60\
    5:;477:10;670:10;477:0;670:0;494:00;687:00;762:;852:;972:;878:0;998:0;1095:;1278:;1501:;17\
    69:;1501:1;1769:1;1992:;2161:;2327:;2490:;2650:;2807:;2961:;3112:;3289:;3289:1;3483:;3624:\
    \x3b3762:;3897:;4029:;1572:10;1838:10;1160:10;1342:10;2053:10;2221:10;1607:000;1873:000;28\
    63:10;3016:10;2386:10;2548:10;2707:10;3348:10;3166:10;3535:10;3383:000;3675:10;4077:10;381\
    2:10;3946:10;4180:;4231:10;4374:;4423:10;4560:;4738:;4607:10;4783:10;4908:;4951:10;5070:;5\
    111:10;5222:;5299:;5441:;5337:10;5477:10;1572:0;1838:0;2053:0;2221:0;1160:0;1342:0;1607:01\
    \x3b1873:01;2863:0;3016:0;2386:0;2548:0;2707:0;3348:0;3535:0;3166:0;3383:01;3675:0;4077:0;\
    3812:0;3946:0;4180:1;4374:1;4231:0;4423:0;4560:1;4738:1;4607:0;4783:0;4908:1;5070:1;4951:0\
    \x3b5111:0;5222:1;5299:1;5441:1;5337:0;5477:0;5570:;5666:;5666:1;5617:00;5751:;5811:;5873:\
    \x3b5873:1;5953:;6035:;6035:1;5993:00;6109:;6159:;6207:;6255:;6255:1;6321:;6387:;6387:1;64\
    77:;6478:;6479:;6480:;6481:;6481:1;6482:;6483:;6483:1;6484:;6485:;6486:;6487:;6488:;6489:;\
    6489:1;2070:00;2238:00;1625:100;1891:100;1625:00;1891:00;1177:00;1359:00;2403:00;2565:00;2\
    880:00;3033:00;2724:00;3552:00;3401:100;3401:00;3183:00;3692:00;3829:00;4094:00;3963:00;56\
    95:0;5600:10;5600:0;5709:01;5834:0;5899:0;5775:0;5913:01;6058:0;5976:10;5976:0;6072:01;612\
    8:0;6224:0;6274:0;6177:0;6288:01;4456:000;4266:000;4474:100;4284:100;4656:100;4638:000;481\
    2:000;4830:100;5136:000;4978:000;5154:100;4996:100;5242:000;5377:100;5359:000;5497:000;551\
    5:100;6404:10;6336:10;6490:;6421:000;6491:;6492:;6493:;6494:;6495:;6496:;6497:;6498:;6499:\
    \x3b6500:;6501:;6502:;6503:;6504:;6505:;4456:01;4474:00;4266:01;4284:00;4656:00;4638:01;48\
    12:01;4830:00;5136:01;5154:00;4978:01;4996:00;5242:01;5377:00;5359:01;5497:01;5515:00;6404\
    :0;6490:0;6336:0;6421:01;6491:1;6492:1;6493:1;6494:1;6495:1;6496:1;6498:1;6497:1;6499:1;65\
    00:1;6501:1;6502:1;6503:1;6504:1;6505:1;6506:;6438:100;6438:00;6353:00;6507:;6508:;6509:;6\
    509:1;6510:;6511:;6512:;6512:1;6513:;6514:;6515:;6516:;6517:;6517:1;6518:;6519:;6520:;6520\
    :1;6521:;6522:;6523:;6524:;6525:;6525:1;6526:;6527:;6528:;6528:1;6529:;6530:;6531:;6532:;6\
    533:;6534:;6534:1;6535:"
/-- The recorded number of reversed routes for row 136. -/
def RouteRow136Reversals : ℕ :=
    (certificateNumeral% "103749938112951765414302022652494849993301968953776190368497017098651\
    297325776895")

/-- The route validity condition for a column of row 136. -/
abbrev RouteRow136Check (j : Fin 302) : Prop :=
  let route := (RouteRow136[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow136Reversals j.val == 1)
    (136, 0 + j.val) = true

theorem RouteRow136OK : ∀ j : Fin 302, RouteRow136Check j :=
  Scan338345.checkRow (w := 302) RouteRow136 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow136Reversals j == 1)
    (136, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 137. -/
def RouteRow137 : Array (Route 2) := doubleRoutes% "88:;156:10;156:0;172:00;279:;307:0;413:;60\
    6:;481:10;674:10;481:0;674:0;497:00;690:00;763:;853:;973:;881:0;1001:0;1096:;1279:;1502:;1\
    770:;1502:1;1770:1;1993:;2162:;2328:;2491:;2651:;2808:;2962:;3113:;3290:;3290:1;3484:;3625\
    :;3763:;3898:;4030:;1576:10;1842:10;1164:10;1346:10;2057:10;2225:10;1612:000;1878:000;2867\
    :10;3020:10;2390:10;2552:10;2711:10;3352:10;3170:10;3539:10;3388:000;3679:10;4081:10;3816:\
    10;3950:10;4181:;4235:10;4375:;4427:10;4561:;4739:;4611:10;4787:10;4909:;4955:10;5071:;511\
    5:10;5223:;5300:;5442:;5341:10;5481:10;1576:0;1842:0;2057:0;2225:0;1164:0;1346:0;1612:01;1\
    878:01;2867:0;3020:0;2390:0;2552:0;2711:0;3352:0;3539:0;3170:0;3388:01;3679:0;4081:0;3816:\
    0;3950:0;4181:1;4375:1;4235:0;4427:0;4561:1;4739:1;4611:0;4787:0;4909:1;5071:1;4955:0;5115\
    :0;5223:1;5300:1;5442:1;5341:0;5481:0;5571:;5667:;5667:1;5620:00;5752:;5812:;5874:;5874:1;\
    5954:;6036:;6036:1;5996:00;6110:;6160:;6208:;6256:;6256:1;6322:;6388:;6388:1;6478:;6536:;6\
    537:;6538:;6539:;6539:1;6540:;6541:;6541:1;6542:;6543:;6544:;6545:;6546:;6547:;6547:1;2073\
    :00;2241:00;1629:100;1895:100;1629:00;1895:00;1180:00;1362:00;2406:00;2568:00;2883:00;3036\
    :00;2727:00;3555:00;3405:100;3405:00;3186:00;3695:00;3832:00;4097:00;3966:00;5698:0;5604:1\
    0;5604:0;5713:01;5837:0;5902:0;5778:0;5917:01;6061:0;5980:10;5980:0;6076:01;6131:0;6227:0;\
    6277:0;6180:0;6292:01;4461:000;4271:000;4478:100;4288:100;4660:100;4643:000;4817:000;4834:\
    100;5141:000;4983:000;5158:100;5000:100;5247:000;5381:100;5364:000;5502:000;5519:100;6408:\
    10;6340:10;6493:10;6425:000;6548:;6549:;6550:;6551:;6552:;6553:;6554:;6555:;6556:;6557:;65\
    58:;6559:;6560:;6561:;6562:;4461:01;4478:00;4271:01;4288:00;4660:00;4643:01;4817:01;4834:0\
    0;5141:01;5158:00;4983:01;5000:00;5247:01;5381:00;5364:01;5502:01;5519:00;6408:0;6493:0;63\
    40:0;6425:01;6548:1;6549:1;6550:0;6551:1;6552:1;6553:1;6555:1;6554:1;6556:1;6557:1;6558:1;\
    6559:1;6560:1;6561:1;6562:1;6507:00;6441:100;6441:00;6356:00;6563:;6564:;6565:;6565:1;6566\
    :;6567:;6568:;6568:1;6569:;6570:;6571:;6572:;6573:;6573:1;6574:;6575:;6576:;6576:1;6577:;6\
    578:;6579:;6580:;6581:;6581:1;6582:;6583:;6584:;6584:1;6585:;6586:;6587:;6588:;6589:;6590:\
    \x3b6590:1;6591:"
/-- The recorded number of reversed routes for row 137. -/
def RouteRow137Reversals : ℕ :=
    (certificateNumeral% "111161536449837169276939591001974277547763055208739399521943417453825\
    263780495359")

/-- The route validity condition for a column of row 137. -/
abbrev RouteRow137Check (j : Fin 302) : Prop :=
  let route := (RouteRow137[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow137Reversals j.val == 1)
    (137, 0 + j.val) = true

theorem RouteRow137OK : ∀ j : Fin 302, RouteRow137Check j :=
  Scan338345.checkRow (w := 302) RouteRow137 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow137Reversals j == 1)
    (137, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 138. -/
def RouteRow138 : Array (Route 2) := doubleRoutes% "89:;157:10;157:0;175:00;280:;308:0;414:;60\
    7:;482:10;675:10;482:0;675:0;500:00;693:00;764:;854:;974:;882:0;1002:0;1097:;1280:;1503:;1\
    771:;1503:1;1771:1;1994:;2163:;2329:;2492:;2652:;2809:;2963:;3114:;3291:;3291:1;3485:;3626\
    :;3764:;3899:;4031:;1577:10;1843:10;1165:10;1347:10;2058:10;2226:10;1613:000;1879:000;2868\
    :10;3021:10;2391:10;2553:10;2712:10;3353:10;3171:10;3540:10;3389:000;3680:10;4082:10;3817:\
    10;3951:10;4182:;4236:10;4376:;4428:10;4562:;4740:;4612:10;4788:10;4910:;4956:10;5072:;511\
    6:10;5224:;5301:;5443:;5342:10;5482:10;1577:0;1843:0;2058:0;2226:0;1165:0;1347:0;1613:01;1\
    879:01;2868:0;3021:0;2391:0;2553:0;2712:0;3353:0;3540:0;3171:0;3389:01;3680:0;4082:0;3817:\
    0;3951:0;4182:1;4376:1;4236:0;4428:0;4562:1;4740:1;4612:0;4788:0;4910:1;5072:1;4956:0;5116\
    :0;5224:1;5301:1;5443:1;5342:0;5482:0;5572:;5668:;5668:1;5623:00;5753:;5813:;5875:;5875:1;\
    5955:;6037:;6037:1;5999:00;6111:;6161:;6209:;6257:;6257:1;6323:;6389:;6389:1;6479:;6537:;6\
    592:;6593:;6594:;6594:1;6595:;6596:;6596:1;6597:;6598:;6599:;6600:;6601:;6602:;6602:1;2076\
    :00;2244:00;1633:100;1899:100;1633:00;1899:00;1183:00;1365:00;2409:00;2571:00;2886:00;3039\
    :00;2730:00;3558:00;3409:100;3409:00;3189:00;3698:00;3835:00;4100:00;3969:00;5699:0;5605:1\
    0;5605:0;5714:01;5838:0;5903:0;5779:0;5918:01;6062:0;5981:10;5981:0;6077:01;6132:0;6228:0;\
    6278:0;6181:0;6293:01;4462:000;4272:000;4482:100;4292:100;4664:100;4644:000;4818:000;4838:\
    100;5142:000;4984:000;5162:100;5004:100;5248:000;5385:100;5365:000;5503:000;5523:100;6409:\
    10;6341:10;6494:10;6426:000;6603:;6604:;6551:10;6605:;6606:;6607:;6608:;6609:;6610:;6611:;\
    6612:;6613:;6614:;6615:;6616:;4462:01;4482:00;4272:01;4292:00;4664:00;4644:01;4818:01;4838\
    :00;5142:01;5162:00;4984:01;5004:00;5248:01;5385:00;5365:01;5503:01;5523:00;6409:0;6494:0;\
    6341:0;6426:01;6603:1;6604:1;6551:0;6605:0;6606:1;6607:1;6609:1;6608:1;6610:1;6611:1;6612:\
    1;6613:1;6614:1;6615:1;6616:1;6510:00;6445:100;6445:00;6359:00;6566:00;6617:;6618:;6618:1;\
    6619:;6620:;6621:;6621:1;6622:;6623:;6624:;6625:;6626:;6626:1;6627:;6628:;6629:;6629:1;663\
    0:;6631:;6632:;6633:;6634:;6634:1;6635:;6636:;6637:;6637:1;6638:;6639:;6640:;6641:;6642:;6\
    643:;6643:1;6644:"
/-- The recorded number of reversed routes for row 138. -/
def RouteRow138Reversals : ℕ :=
    (certificateNumeral% "229734445080243299620266231517159793177999411880533298087341272870322\
    404287578111")

/-- The route validity condition for a column of row 138. -/
abbrev RouteRow138Check (j : Fin 302) : Prop :=
  let route := (RouteRow138[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow138Reversals j.val == 1)
    (138, 0 + j.val) = true

theorem RouteRow138OK : ∀ j : Fin 302, RouteRow138Check j :=
  Scan338345.checkRow (w := 302) RouteRow138 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow138Reversals j == 1)
    (138, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 139. -/
def RouteRow139 : Array (Route 2) := doubleRoutes% "90:;154:10;154:0;173:00;281:;305:0;415:;60\
    8:;479:10;672:10;479:0;672:0;498:00;691:00;765:;855:;975:;879:0;999:0;1098:;1281:;1504:;17\
    72:;1504:1;1772:1;1995:;2164:;2330:;2493:;2653:;2810:;2964:;3115:;3292:;3292:1;3486:;3627:\
    \x3b3765:;3900:;4032:;1574:10;1840:10;1162:10;1344:10;2055:10;2223:10;1610:000;1876:000;28\
    65:10;3018:10;2388:10;2550:10;2709:10;3350:10;3168:10;3537:10;3386:000;3677:10;4079:10;381\
    4:10;3948:10;4183:;4233:10;4377:;4425:10;4563:;4741:;4609:10;4785:10;4911:;4953:10;5073:;5\
    113:10;5225:;5302:;5444:;5339:10;5479:10;1574:0;1840:0;2055:0;2223:0;1162:0;1344:0;1610:01\
    \x3b1876:01;2865:0;3018:0;2388:0;2550:0;2709:0;3350:0;3537:0;3168:0;3386:01;3677:0;4079:0;\
    3814:0;3948:0;4183:1;4377:1;4233:0;4425:0;4563:1;4741:1;4609:0;4785:0;4911:1;5073:1;4953:0\
    \x3b5113:0;5225:1;5302:1;5444:1;5339:0;5479:0;5573:;5669:;5669:1;5621:00;5754:;5814:;5876:\
    \x3b5876:1;5956:;6038:;6038:1;5997:00;6112:;6162:;6210:;6258:;6258:1;6324:;6390:;6390:1;64\
    80:;6538:;6593:;6645:;6646:;6646:1;6647:;6648:;6648:1;6649:;6650:;6651:;6652:;6653:;6654:;\
    6654:1;2074:00;2242:00;1630:100;1896:100;1630:00;1896:00;1181:00;1363:00;2407:00;2569:00;2\
    884:00;3037:00;2728:00;3556:00;3406:100;3406:00;3187:00;3696:00;3833:00;4098:00;3967:00;56\
    96:0;5602:10;5602:0;5711:01;5835:0;5900:0;5776:0;5915:01;6059:0;5978:10;5978:0;6074:01;612\
    9:0;6225:0;6275:0;6178:0;6290:01;4459:000;4269:000;4479:100;4289:100;4661:100;4641:000;481\
    5:000;4835:100;5139:000;4981:000;5159:100;5001:100;5245:000;5382:100;5362:000;5500:000;552\
    0:100;6406:10;6338:10;6491:10;6423:000;6655:;6656:;6548:10;6603:10;6657:;6658:;6659:;6660:\
    \x3b6661:;6662:;6663:;6664:;6665:;6666:;6667:;4459:01;4479:00;4269:01;4289:00;4661:00;4641\
    :01;4815:01;4835:00;5139:01;5159:00;4981:01;5001:00;5245:01;5382:00;5362:01;5500:01;5520:0\
    0;6406:0;6491:0;6338:0;6423:01;6655:0;6656:1;6548:0;6603:0;6657:1;6658:1;6660:1;6659:1;666\
    1:1;6662:1;6663:1;6664:1;6665:1;6666:1;6667:1;6508:00;6442:100;6442:00;6357:00;6564:00;666\
    8:;6669:;6669:1;6617:00;6670:;6671:;6671:1;6672:;6673:;6674:;6675:;6676:;6676:1;6677:;6678\
    :;6679:;6679:1;6680:;6681:;6682:;6683:;6684:;6684:1;6685:;6686:;6687:;6687:1;6688:;6689:;6\
    690:;6691:;6692:;6693:;6693:1;6694:"
/-- The recorded number of reversed routes for row 139. -/
def RouteRow139Reversals : ℕ :=
    (certificateNumeral% "212687226130085616340132035370087924501940023662166222009940131455685\
    2829989896191")

/-- The route validity condition for a column of row 139. -/
abbrev RouteRow139Check (j : Fin 302) : Prop :=
  let route := (RouteRow139[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow139Reversals j.val == 1)
    (139, 0 + j.val) = true

theorem RouteRow139OK : ∀ j : Fin 302, RouteRow139Check j :=
  Scan338345.checkRow (w := 302) RouteRow139 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow139Reversals j == 1)
    (139, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 140. -/
def RouteRow140 : Array (Route 2) := doubleRoutes% "91:;155:10;158:0;174:100;282:;306:10;416:;\
    609:;480:10;673:10;483:0;676:0;499:100;692:100;766:;856:;976:;880:10;1000:10;1099:;1282:;1\
    505:;1773:;1506:1;1774:1;1996:;2165:;2331:;2494:;2654:;2811:;2965:;3116:;3293:;3294:1;3487\
    :;3628:;3766:;3901:;4033:;1575:10;1841:10;1163:10;1345:10;2056:10;2224:10;1611:000;1877:00\
    0;2866:10;3019:10;2389:10;2551:10;2710:10;3351:10;3169:10;3538:10;3387:000;3678:10;4080:10\
    \x3b3815:10;3949:10;4184:;4234:10;4378:;4426:10;4564:;4742:;4610:10;4786:10;4912:;4954:10;\
    5074:;5114:10;5226:;5303:;5445:;5340:10;5480:10;1578:0;1844:0;2059:0;2227:0;1166:0;1348:0;\
    1614:01;1880:01;2869:0;3022:0;2392:0;2554:0;2713:0;3354:0;3541:0;3172:0;3390:01;3681:0;408\
    3:0;3818:0;3952:0;4185:1;4379:1;4237:0;4429:0;4565:1;4743:1;4613:0;4789:0;4913:1;5075:1;49\
    57:0;5117:0;5227:1;5304:1;5446:1;5343:0;5483:0;5574:;5670:;5671:1;5622:100;5755:;5815:;587\
    7:;5878:1;5957:;6039:;6040:1;5998:100;6113:;6163:;6211:;6259:;6260:1;6325:;6391:;6392:1;64\
    81:;6539:;6594:;6646:;6695:;6696:;6697:;6698:;6699:;6700:;6701:;6702:;6703:;6704:;6705:;67\
    06:;2075:100;2243:100;1631:100;1897:100;1632:00;1898:00;1182:100;1364:100;2408:100;2570:10\
    0;2885:100;3038:100;2729:100;3557:100;3407:100;3408:00;3188:100;3697:100;3834:100;4099:100\
    \x3b3968:100;5697:10;5603:10;5606:0;5712:000;5836:10;5901:10;5777:10;5916:000;6060:10;5979\
    :10;5982:0;6075:000;6130:10;6226:10;6276:10;6179:10;6291:000;4460:000;4270:000;4480:100;42\
    90:100;4662:100;4642:000;4816:000;4836:100;5140:000;4982:000;5160:100;5002:100;5246:000;53\
    83:100;5363:000;5501:000;5521:100;6407:10;6339:10;6492:10;6424:000;6656:10;6707:;6549:10;6\
    604:10;6708:;6709:;6710:;6711:;6712:;6713:;6714:;6715:;6716:;6717:;6718:;4463:01;4481:00;4\
    273:01;4291:00;4663:00;4645:01;4819:01;4837:00;5143:01;5161:00;4985:01;5003:00;5249:01;538\
    4:00;5366:01;5504:01;5522:00;6410:0;6495:0;6342:0;6427:01;6657:0;6708:0;6552:0;6606:0;6719\
    :;6720:;6721:;6722:;6723:;6724:;6725:;6726:;6727:;6728:;6729:;6509:100;6443:100;6444:00;63\
    58:100;6565:100;6669:100;6730:;6731:;6618:100;6732:;6733:;6734:;6735:;6736:;6737:;6738:;67\
    39:;6740:;6741:;6742:;6743:;6744:;6745:;6746:;6747:;6748:;6749:;6750:;6751:;6752:;6753:;67\
    54:;6755:;6756:;6757:;6758:;6759:;6760:;6761:;6762:"
/-- The recorded number of reversed routes for row 140. -/
def RouteRow140Reversals : ℕ :=
    (certificateNumeral% "236401491237172831818619121896524435480067248045492678734930844819942\
    6438397427711")

/-- The route validity condition for a column of row 140. -/
abbrev RouteRow140Check (j : Fin 302) : Prop :=
  let route := (RouteRow140[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow140Reversals j.val == 1)
    (140, 0 + j.val) = true

theorem RouteRow140OK : ∀ j : Fin 302, RouteRow140Check j :=
  Scan338345.checkRow (w := 302) RouteRow140 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow140Reversals j == 1)
    (140, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 142. -/
def RouteRow142 : Array (Route 2) := doubleRoutes% "92:;160:10;160:0;178:00;283:;310:0;417:;61\
    0:;485:10;678:10;485:0;678:0;503:00;696:00;767:;857:;977:;884:0;1004:0;1100:;1283:;1507:;1\
    775:;1507:1;1775:1;1997:;2166:;2332:;2495:;2655:;2812:;2966:;3117:;3295:;3295:1;3488:;3629\
    :;3767:;3902:;4034:;1580:10;1846:10;1168:10;1350:10;2061:10;2229:10;1617:000;1883:000;2871\
    :10;3024:10;2394:10;2556:10;2715:10;3356:10;3174:10;3543:10;3393:000;3683:10;4085:10;3820:\
    10;3954:10;4186:;4239:10;4380:;4431:10;4566:;4744:;4615:10;4791:10;4914:;4959:10;5076:;511\
    9:10;5228:;5305:;5447:;5345:10;5485:10;1580:0;1846:0;2061:0;2229:0;1168:0;1350:0;1617:01;1\
    883:01;2871:0;3024:0;2394:0;2556:0;2715:0;3356:0;3543:0;3174:0;3393:01;3683:0;4085:0;3820:\
    0;3954:0;4186:1;4380:1;4239:0;4431:0;4566:1;4744:1;4615:0;4791:0;4914:1;5076:1;4959:0;5119\
    :0;5228:1;5305:1;5447:1;5345:0;5485:0;5575:;5672:;5672:1;5626:00;5756:;5816:;5879:;5879:1;\
    5958:;6041:;6041:1;6002:00;6114:;6164:;6212:;6261:;6261:1;6326:;6393:;6393:1;6482:;6540:;6\
    595:;6647:;6697:;6697:1;6763:;6764:;6764:1;6765:;6766:;6767:;6768:;6769:;6770:;6770:1;2079\
    :00;2247:00;1637:100;1903:100;1637:00;1903:00;1186:00;1368:00;2412:00;2574:00;2889:00;3042\
    :00;2733:00;3561:00;3413:100;3413:00;3192:00;3701:00;3838:00;4103:00;3972:00;5701:0;5608:1\
    0;5608:0;5717:01;5840:0;5905:0;5781:0;5921:01;6064:0;5984:10;5984:0;6080:01;6134:0;6230:0;\
    6280:0;6183:0;6296:01;4466:000;4276:000;4486:100;4296:100;4668:100;4648:000;4822:000;4842:\
    100;5146:000;4988:000;5166:100;5008:100;5252:000;5389:100;5369:000;5507:000;5527:100;6412:\
    10;6344:10;6497:10;6430:000;6659:10;6710:10;6554:10;6608:10;6722:000;6771:;6772:;6773:;677\
    4:;6775:;6776:;6777:;6778:;6779:;6780:;4466:01;4486:00;4276:01;4296:00;4668:00;4648:01;482\
    2:01;4842:00;5146:01;5166:00;4988:01;5008:00;5252:01;5389:00;5369:01;5507:01;5527:00;6412:\
    0;6497:0;6344:0;6430:01;6659:0;6710:0;6554:0;6608:0;6722:01;6771:1;6773:1;6772:0;6774:1;67\
    75:1;6776:1;6777:1;6778:1;6779:1;6780:1;6513:00;6449:100;6449:00;6362:00;6569:00;6672:00;6\
    735:100;6735:00;6622:00;6781:;6782:;6782:1;6783:;6784:;6785:;6786:;6787:;6787:1;6788:;6789\
    :;6790:;6790:1;6791:;6792:;6793:;6794:;6795:;6795:1;6796:;6797:;6798:;6798:1;6799:;6800:;6\
    801:;6802:;6803:;6804:;6804:1;6805:"
/-- The recorded number of reversed routes for row 142. -/
def RouteRow142Reversals : ℕ :=
    (certificateNumeral% "378690067144496778196915842565495257755880974599884792089232844791916\
    1849312968703")

/-- The route validity condition for a column of row 142. -/
abbrev RouteRow142Check (j : Fin 302) : Prop :=
  let route := (RouteRow142[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow142Reversals j.val == 1)
    (142, 0 + j.val) = true

theorem RouteRow142OK : ∀ j : Fin 302, RouteRow142Check j :=
  Scan338345.checkRow (w := 302) RouteRow142 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow142Reversals j == 1)
    (142, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 143. -/
def RouteRow143 : Array (Route 2) := doubleRoutes% "93:;159:10;162:0;177:100;284:;309:10;418:;\
    611:;484:10;677:10;487:0;680:0;502:100;695:100;768:;858:;978:;883:10;1003:10;1101:;1284:;1\
    508:;1776:;1509:1;1777:1;1998:;2167:;2333:;2496:;2656:;2813:;2967:;3118:;3296:;3297:1;3489\
    :;3630:;3768:;3903:;4035:;1579:10;1845:10;1167:10;1349:10;2060:10;2228:10;1615:000;1881:00\
    0;2870:10;3023:10;2393:10;2555:10;2714:10;3355:10;3173:10;3542:10;3391:000;3682:10;4084:10\
    \x3b3819:10;3953:10;4187:;4238:10;4381:;4430:10;4567:;4745:;4614:10;4790:10;4915:;4958:10;\
    5077:;5118:10;5229:;5306:;5448:;5344:10;5484:10;1582:0;1848:0;2063:0;2231:0;1170:0;1352:0;\
    1618:01;1884:01;2873:0;3026:0;2396:0;2558:0;2717:0;3358:0;3545:0;3176:0;3394:01;3685:0;408\
    7:0;3822:0;3956:0;4188:1;4382:1;4241:0;4433:0;4568:1;4746:1;4617:0;4793:0;4916:1;5078:1;49\
    61:0;5121:0;5230:1;5307:1;5449:1;5347:0;5487:0;5576:;5673:;5674:1;5625:100;5757:;5817:;588\
    0:;5881:1;5959:;6042:;6043:1;6001:100;6115:;6165:;6213:;6262:;6263:1;6327:;6394:;6395:1;64\
    83:;6541:;6596:;6648:;6698:;6699:1;6764:;6806:;6807:;6808:;6809:;6810:;6811:;6812:;6813:;6\
    814:;2078:100;2246:100;1635:100;1901:100;1636:00;1902:00;1185:100;1367:100;2411:100;2573:1\
    00;2888:100;3041:100;2732:100;3560:100;3411:100;3412:00;3191:100;3700:100;3837:100;4102:10\
    0;3971:100;5700:10;5607:10;5610:0;5715:000;5839:10;5904:10;5780:10;5919:000;6063:10;5983:1\
    0;5986:0;6078:000;6133:10;6229:10;6279:10;6182:10;6294:000;4464:000;4274:000;4484:100;4294\
    :100;4666:100;4646:000;4820:000;4840:100;5144:000;4986:000;5164:100;5006:100;5250:000;5387\
    :100;5367:000;5505:000;5525:100;6411:10;6343:10;6496:10;6428:000;6658:10;6709:10;6553:10;6\
    607:10;6720:000;6815:;6771:10;6816:;6817:;6818:;6819:;6820:;6821:;6822:;6823:;4467:01;4485\
    :00;4277:01;4295:00;4667:00;4649:01;4823:01;4841:00;5147:01;5165:00;4989:01;5007:00;5253:0\
    1;5388:00;5370:01;5508:01;5526:00;6414:0;6499:0;6346:0;6431:01;6661:0;6712:0;6556:0;6610:0\
    \x3b6723:01;6817:0;6824:;6774:0;6825:;6826:;6827:;6828:;6829:;6830:;6831:;6512:100;6447:10\
    0;6448:00;6361:100;6568:100;6671:100;6733:100;6734:00;6621:100;6832:;6833:;6834:;6782:100;\
    6835:;6836:;6837:;6838:;6839:;6840:;6841:;6842:;6843:;6844:;6845:;6846:;6847:;6848:;6849:;\
    6850:;6851:;6852:;6853:;6854:;6855:;6856:;6857:;6858:;6859:;6860:;6861:"
/-- The recorded number of reversed routes for row 143. -/
def RouteRow143Reversals : ℕ :=
    (certificateNumeral% "341411093494775620579725480300733719326822879892030668365627245468549\
    26399213404159")

/-- The route validity condition for a column of row 143. -/
abbrev RouteRow143Check (j : Fin 302) : Prop :=
  let route := (RouteRow143[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow143Reversals j.val == 1)
    (143, 0 + j.val) = true

theorem RouteRow143OK : ∀ j : Fin 302, RouteRow143Check j :=
  Scan338345.checkRow (w := 302) RouteRow143 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow143Reversals j == 1)
    (143, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 145. -/
def RouteRow145 : Array (Route 2) := doubleRoutes% "94:;161:10;161:0;176:00;285:;311:0;419:;61\
    2:;486:10;679:10;486:0;679:0;501:00;694:00;769:;859:;979:;885:0;1005:0;1102:;1285:;1510:;1\
    778:;1510:1;1778:1;1999:;2168:;2334:;2497:;2657:;2814:;2968:;3119:;3298:;3298:1;3490:;3631\
    :;3769:;3904:;4036:;1581:10;1847:10;1169:10;1351:10;2062:10;2230:10;1616:000;1882:000;2872\
    :10;3025:10;2395:10;2557:10;2716:10;3357:10;3175:10;3544:10;3392:000;3684:10;4086:10;3821:\
    10;3955:10;4189:;4240:10;4383:;4432:10;4569:;4747:;4616:10;4792:10;4917:;4960:10;5079:;512\
    0:10;5231:;5308:;5450:;5346:10;5486:10;1581:0;1847:0;2062:0;2230:0;1169:0;1351:0;1616:01;1\
    882:01;2872:0;3025:0;2395:0;2557:0;2716:0;3357:0;3544:0;3175:0;3392:01;3684:0;4086:0;3821:\
    0;3955:0;4189:1;4383:1;4240:0;4432:0;4569:1;4747:1;4616:0;4792:0;4917:1;5079:1;4960:0;5120\
    :0;5231:1;5308:1;5450:1;5346:0;5486:0;5577:;5675:;5675:1;5624:00;5758:;5818:;5882:;5882:1;\
    5960:;6044:;6044:1;6000:00;6116:;6166:;6214:;6264:;6264:1;6328:;6396:;6396:1;6484:;6542:;6\
    597:;6649:;6700:;6700:1;6765:;6808:;6808:1;6862:;6863:;6864:;6865:;6866:;6867:;6867:1;2077\
    :00;2245:00;1634:100;1900:100;1634:00;1900:00;1184:00;1366:00;2410:00;2572:00;2887:00;3040\
    :00;2731:00;3559:00;3410:100;3410:00;3190:00;3699:00;3836:00;4101:00;3970:00;5702:0;5609:1\
    0;5609:0;5716:01;5841:0;5906:0;5782:0;5920:01;6065:0;5985:10;5985:0;6079:01;6135:0;6231:0;\
    6281:0;6184:0;6295:01;4465:000;4275:000;4483:100;4293:100;4665:100;4647:000;4821:000;4839:\
    100;5145:000;4987:000;5163:100;5005:100;5251:000;5386:100;5368:000;5506:000;5524:100;6413:\
    10;6345:10;6498:10;6429:000;6660:10;6711:10;6555:10;6609:10;6721:000;6816:10;6773:10;6868:\
    \x3b6824:000;6869:;6870:;6871:;6872:;6873:;6874:;4465:01;4483:00;4275:01;4293:00;4665:00;4\
    647:01;4821:01;4839:00;5145:01;5163:00;4987:01;5005:00;5251:01;5386:00;5368:01;5506:01;552\
    4:00;6413:0;6498:0;6345:0;6429:01;6660:0;6711:0;6555:0;6609:0;6721:01;6816:0;6868:0;6773:0\
    \x3b6824:01;6869:1;6870:1;6871:1;6872:1;6873:1;6874:1;6511:00;6446:100;6446:00;6360:00;656\
    7:00;6670:00;6732:100;6732:00;6620:00;6875:;6832:100;6832:00;6781:00;6876:;6877:;6878:;687\
    9:;6879:1;6880:;6881:;6882:;6882:1;6883:;6884:;6885:;6886:;6887:;6887:1;6888:;6889:;6890:;\
    6890:1;6891:;6892:;6893:;6894:;6895:;6896:;6896:1;6897:"
/-- The recorded number of reversed routes for row 145. -/
def RouteRow145Reversals : ℕ :=
    (certificateNumeral% "569068328003035988782427569995417948311361016989174296813530880668236\
    89768225734655")

/-- The route validity condition for a column of row 145. -/
abbrev RouteRow145Check (j : Fin 302) : Prop :=
  let route := (RouteRow145[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow145Reversals j.val == 1)
    (145, 0 + j.val) = true

theorem RouteRow145OK : ∀ j : Fin 302, RouteRow145Check j :=
  Scan338345.checkRow (w := 302) RouteRow145 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow145Reversals j == 1)
    (145, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 146. -/
def RouteRow146 : Array (Route 2) := doubleRoutes% "95:;163:10;163:0;179:00;286:;312:0;420:;61\
    3:;488:10;681:10;488:0;681:0;504:00;697:00;770:;860:;980:;886:0;1006:0;1103:;1286:;1511:;1\
    779:;1511:1;1779:1;2000:;2169:;2335:;2498:;2658:;2815:;2969:;3120:;3299:;3299:1;3491:;3632\
    :;3770:;3905:;4037:;1583:10;1849:10;1171:10;1353:10;2064:10;2232:10;1619:000;1885:000;2874\
    :10;3027:10;2397:10;2559:10;2718:10;3359:10;3177:10;3546:10;3395:000;3686:10;4088:10;3823:\
    10;3957:10;4190:;4242:10;4384:;4434:10;4570:;4748:;4618:10;4794:10;4918:;4962:10;5080:;512\
    2:10;5232:;5309:;5451:;5348:10;5488:10;1583:0;1849:0;2064:0;2232:0;1171:0;1353:0;1619:01;1\
    885:01;2874:0;3027:0;2397:0;2559:0;2718:0;3359:0;3546:0;3177:0;3395:01;3686:0;4088:0;3823:\
    0;3957:0;4190:1;4384:1;4242:0;4434:0;4570:1;4748:1;4618:0;4794:0;4918:1;5080:1;4962:0;5122\
    :0;5232:1;5309:1;5451:1;5348:0;5488:0;5578:;5676:;5676:1;5627:00;5759:;5819:;5883:;5883:1;\
    5961:;6045:;6045:1;6003:00;6117:;6167:;6215:;6265:;6265:1;6329:;6397:;6397:1;6485:;6543:;6\
    598:;6650:;6701:;6701:1;6766:;6809:;6809:1;6863:;6898:;6899:;6900:;6901:;6902:;6902:1;2080\
    :00;2248:00;1638:100;1904:100;1638:00;1904:00;1187:00;1369:00;2413:00;2575:00;2890:00;3043\
    :00;2734:00;3562:00;3414:100;3414:00;3193:00;3702:00;3839:00;4104:00;3973:00;5703:0;5611:1\
    0;5611:0;5718:01;5842:0;5907:0;5783:0;5922:01;6066:0;5987:10;5987:0;6081:01;6136:0;6232:0;\
    6282:0;6185:0;6297:01;4468:000;4278:000;4487:100;4297:100;4669:100;4650:000;4824:000;4843:\
    100;5148:000;4990:000;5167:100;5009:100;5254:000;5390:100;5371:000;5509:000;5528:100;6415:\
    10;6347:10;6500:10;6432:000;6662:10;6713:10;6557:10;6611:10;6724:000;6818:10;6775:10;6869:\
    10;6826:000;6903:;6904:;6905:;6906:;6907:;6908:;4468:01;4487:00;4278:01;4297:00;4669:00;46\
    50:01;4824:01;4843:00;5148:01;5167:00;4990:01;5009:00;5254:01;5390:00;5371:01;5509:01;5528\
    :00;6415:0;6500:0;6347:0;6432:01;6662:0;6713:0;6557:0;6611:0;6724:01;6818:0;6869:0;6775:0;\
    6826:01;6903:0;6904:1;6905:1;6906:1;6907:1;6908:1;6514:00;6450:100;6450:00;6363:00;6570:00\
    \x3b6673:00;6736:100;6736:00;6623:00;6876:00;6835:100;6835:00;6784:00;6909:;6910:;6911:;69\
    12:;6912:1;6913:;6914:;6915:;6915:1;6916:;6917:;6918:;6919:;6920:;6920:1;6921:;6922:;6923:\
    \x3b6923:1;6924:;6925:;6926:;6927:;6928:;6929:;6929:1;6930:"
/-- The recorded number of reversed routes for row 146. -/
def RouteRow146Reversals : ℕ :=
    (certificateNumeral% "607012237725212137073269212815202356752966180515045958462255266759207\
    36853652668415")

/-- The route validity condition for a column of row 146. -/
abbrev RouteRow146Check (j : Fin 302) : Prop :=
  let route := (RouteRow146[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow146Reversals j.val == 1)
    (146, 0 + j.val) = true

theorem RouteRow146OK : ∀ j : Fin 302, RouteRow146Check j :=
  Scan338345.checkRow (w := 302) RouteRow146 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow146Reversals j == 1)
    (146, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 147. -/
def RouteRow147 : Array (Route 2) := doubleRoutes% "96:;166:10;166:0;180:00;287:;315:0;421:;61\
    4:;491:10;684:10;491:0;684:0;505:00;698:00;771:;861:;981:;889:0;1009:0;1104:;1287:;1512:;1\
    780:;1512:1;1780:1;2001:;2170:;2336:;2499:;2659:;2816:;2970:;3121:;3300:;3300:1;3492:;3633\
    :;3771:;3906:;4038:;1586:10;1852:10;1174:10;1356:10;2067:10;2235:10;1622:000;1888:000;2877\
    :10;3030:10;2400:10;2562:10;2721:10;3362:10;3180:10;3549:10;3398:000;3689:10;4091:10;3826:\
    10;3960:10;4191:;4245:10;4385:;4437:10;4571:;4749:;4621:10;4797:10;4919:;4965:10;5081:;512\
    5:10;5233:;5310:;5452:;5351:10;5491:10;1586:0;1852:0;2067:0;2235:0;1174:0;1356:0;1622:01;1\
    888:01;2877:0;3030:0;2400:0;2562:0;2721:0;3362:0;3549:0;3180:0;3398:01;3689:0;4091:0;3826:\
    0;3960:0;4191:1;4385:1;4245:0;4437:0;4571:1;4749:1;4621:0;4797:0;4919:1;5081:1;4965:0;5125\
    :0;5233:1;5310:1;5452:1;5351:0;5491:0;5579:;5677:;5677:1;5628:00;5760:;5820:;5884:;5884:1;\
    5962:;6046:;6046:1;6004:00;6118:;6168:;6216:;6266:;6266:1;6330:;6398:;6398:1;6486:;6544:;6\
    599:;6651:;6702:;6702:1;6767:;6810:;6810:1;6864:;6899:;6931:;6932:;6933:;6934:;6934:1;2081\
    :00;2249:00;1639:100;1905:100;1639:00;1905:00;1188:00;1370:00;2414:00;2576:00;2891:00;3044\
    :00;2735:00;3563:00;3415:100;3415:00;3194:00;3703:00;3840:00;4105:00;3974:00;5706:0;5614:1\
    0;5614:0;5721:01;5845:0;5910:0;5786:0;5925:01;6069:0;5990:10;5990:0;6084:01;6139:0;6235:0;\
    6285:0;6188:0;6300:01;4471:000;4281:000;4488:100;4298:100;4670:100;4653:000;4827:000;4844:\
    100;5151:000;4993:000;5168:100;5010:100;5257:000;5391:100;5374:000;5512:000;5529:100;6418:\
    10;6350:10;6503:10;6435:000;6665:10;6716:10;6560:10;6614:10;6727:000;6821:10;6778:10;6872:\
    10;6829:000;6906:10;6935:;6936:;6937:;6938:;6939:;4471:01;4488:00;4281:01;4298:00;4670:00;\
    4653:01;4827:01;4844:00;5151:01;5168:00;4993:01;5010:00;5257:01;5391:00;5374:01;5512:01;55\
    29:00;6418:0;6503:0;6350:0;6435:01;6665:0;6716:0;6560:0;6614:0;6727:01;6821:0;6872:0;6778:\
    0;6829:01;6906:0;6935:1;6936:1;6937:0;6938:1;6939:1;6515:00;6451:100;6451:00;6364:00;6571:\
    00;6674:00;6737:100;6737:00;6624:00;6877:00;6836:100;6836:00;6785:00;6910:00;6940:;6941:;6\
    942:;6942:1;6943:;6944:;6945:;6945:1;6946:;6947:;6948:;6949:;6950:;6950:1;6951:;6952:;6953\
    :;6953:1;6954:;6955:;6956:;6957:;6958:;6959:;6959:1;6960:"
/-- The recorded number of reversed routes for row 147. -/
def RouteRow147Reversals : ℕ :=
    (certificateNumeral% "121410552991289147388120161134550258177912303851282320604744649422809\
    932586352115711")

/-- The route validity condition for a column of row 147. -/
abbrev RouteRow147Check (j : Fin 302) : Prop :=
  let route := (RouteRow147[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow147Reversals j.val == 1)
    (147, 0 + j.val) = true

theorem RouteRow147OK : ∀ j : Fin 302, RouteRow147Check j :=
  Scan338345.checkRow (w := 302) RouteRow147 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow147Reversals j == 1)
    (147, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 148. -/
def RouteRow148 : Array (Route 2) := doubleRoutes% "97:;167:10;167:0;183:00;288:;316:0;422:;61\
    5:;492:10;685:10;492:0;685:0;508:00;701:00;772:;862:;982:;890:0;1010:0;1105:;1288:;1513:;1\
    781:;1513:1;1781:1;2002:;2171:;2337:;2500:;2660:;2817:;2971:;3122:;3301:;3301:1;3493:;3634\
    :;3772:;3907:;4039:;1587:10;1853:10;1175:10;1357:10;2068:10;2236:10;1623:000;1889:000;2878\
    :10;3031:10;2401:10;2563:10;2722:10;3363:10;3181:10;3550:10;3399:000;3690:10;4092:10;3827:\
    10;3961:10;4192:;4246:10;4386:;4438:10;4572:;4750:;4622:10;4798:10;4920:;4966:10;5082:;512\
    6:10;5234:;5311:;5453:;5352:10;5492:10;1587:0;1853:0;2068:0;2236:0;1175:0;1357:0;1623:01;1\
    889:01;2878:0;3031:0;2401:0;2563:0;2722:0;3363:0;3550:0;3181:0;3399:01;3690:0;4092:0;3827:\
    0;3961:0;4192:1;4386:1;4246:0;4438:0;4572:1;4750:1;4622:0;4798:0;4920:1;5082:1;4966:0;5126\
    :0;5234:1;5311:1;5453:1;5352:0;5492:0;5580:;5678:;5678:1;5631:00;5761:;5821:;5885:;5885:1;\
    5963:;6047:;6047:1;6007:00;6119:;6169:;6217:;6267:;6267:1;6331:;6399:;6399:1;6487:;6545:;6\
    600:;6652:;6703:;6703:1;6768:;6811:;6811:1;6865:;6900:;6932:;6961:;6962:;6963:;6963:1;2084\
    :00;2252:00;1643:100;1909:100;1643:00;1909:00;1191:00;1373:00;2417:00;2579:00;2894:00;3047\
    :00;2738:00;3566:00;3419:100;3419:00;3197:00;3706:00;3843:00;4108:00;3977:00;5707:0;5615:1\
    0;5615:0;5722:01;5846:0;5911:0;5787:0;5926:01;6070:0;5991:10;5991:0;6085:01;6140:0;6236:0;\
    6286:0;6189:0;6301:01;4472:000;4282:000;4492:100;4302:100;4674:100;4654:000;4828:000;4848:\
    100;5152:000;4994:000;5172:100;5014:100;5258:000;5395:100;5375:000;5513:000;5533:100;6419:\
    10;6351:10;6504:10;6436:000;6666:10;6717:10;6561:10;6615:10;6728:000;6822:10;6779:10;6873:\
    10;6830:000;6907:10;6964:;6965:;6938:10;6966:;6967:;4472:01;4492:00;4282:01;4302:00;4674:0\
    0;4654:01;4828:01;4848:00;5152:01;5172:00;4994:01;5014:00;5258:01;5395:00;5375:01;5513:01;\
    5533:00;6419:0;6504:0;6351:0;6436:01;6666:0;6717:0;6561:0;6615:0;6728:01;6822:0;6873:0;677\
    9:0;6830:01;6907:0;6964:1;6965:1;6938:0;6966:0;6967:1;6518:00;6455:100;6455:00;6367:00;657\
    4:00;6677:00;6741:100;6741:00;6627:00;6880:00;6840:100;6840:00;6788:00;6913:00;6943:00;696\
    8:;6969:;6969:1;6970:;6971:;6972:;6972:1;6973:;6974:;6975:;6976:;6977:;6977:1;6978:;6979:;\
    6980:;6980:1;6981:;6982:;6983:;6984:;6985:;6986:;6986:1;6987:"
/-- The recorded number of reversed routes for row 148. -/
def RouteRow148Reversals : ℕ :=
    (certificateNumeral% "242829211428825024859686641022100226183274333083199272735712053369303\
    004465604853759")

/-- The route validity condition for a column of row 148. -/
abbrev RouteRow148Check (j : Fin 302) : Prop :=
  let route := (RouteRow148[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow148Reversals j.val == 1)
    (148, 0 + j.val) = true

theorem RouteRow148OK : ∀ j : Fin 302, RouteRow148Check j :=
  Scan338345.checkRow (w := 302) RouteRow148 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow148Reversals j == 1)
    (148, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 149. -/
def RouteRow149 : Array (Route 2) := doubleRoutes% "98:;164:10;164:0;181:00;289:;313:0;423:;61\
    6:;489:10;682:10;489:0;682:0;506:00;699:00;773:;863:;983:;887:0;1007:0;1106:;1289:;1514:;1\
    782:;1514:1;1782:1;2003:;2172:;2338:;2501:;2661:;2818:;2972:;3123:;3302:;3302:1;3494:;3635\
    :;3773:;3908:;4040:;1584:10;1850:10;1172:10;1354:10;2065:10;2233:10;1620:000;1886:000;2875\
    :10;3028:10;2398:10;2560:10;2719:10;3360:10;3178:10;3547:10;3396:000;3687:10;4089:10;3824:\
    10;3958:10;4193:;4243:10;4387:;4435:10;4573:;4751:;4619:10;4795:10;4921:;4963:10;5083:;512\
    3:10;5235:;5312:;5454:;5349:10;5489:10;1584:0;1850:0;2065:0;2233:0;1172:0;1354:0;1620:01;1\
    886:01;2875:0;3028:0;2398:0;2560:0;2719:0;3360:0;3547:0;3178:0;3396:01;3687:0;4089:0;3824:\
    0;3958:0;4193:1;4387:1;4243:0;4435:0;4573:1;4751:1;4619:0;4795:0;4921:1;5083:1;4963:0;5123\
    :0;5235:1;5312:1;5454:1;5349:0;5489:0;5581:;5679:;5679:1;5629:00;5762:;5822:;5886:;5886:1;\
    5964:;6048:;6048:1;6005:00;6120:;6170:;6218:;6268:;6268:1;6332:;6400:;6400:1;6488:;6546:;6\
    601:;6653:;6704:;6704:1;6769:;6812:;6812:1;6866:;6901:;6933:;6962:;6988:;6989:;6989:1;2082\
    :00;2250:00;1640:100;1906:100;1640:00;1906:00;1189:00;1371:00;2415:00;2577:00;2892:00;3045\
    :00;2736:00;3564:00;3416:100;3416:00;3195:00;3704:00;3841:00;4106:00;3975:00;5704:0;5612:1\
    0;5612:0;5719:01;5843:0;5908:0;5784:0;5923:01;6067:0;5988:10;5988:0;6082:01;6137:0;6233:0;\
    6283:0;6186:0;6298:01;4469:000;4279:000;4489:100;4299:100;4671:100;4651:000;4825:000;4845:\
    100;5149:000;4991:000;5169:100;5011:100;5255:000;5392:100;5372:000;5510:000;5530:100;6416:\
    10;6348:10;6501:10;6433:000;6663:10;6714:10;6558:10;6612:10;6725:000;6819:10;6776:10;6870:\
    10;6827:000;6904:10;6990:;6991:;6935:10;6964:10;6992:;4469:01;4489:00;4279:01;4299:00;4671\
    :00;4651:01;4825:01;4845:00;5149:01;5169:00;4991:01;5011:00;5255:01;5392:00;5372:01;5510:0\
    1;5530:00;6416:0;6501:0;6348:0;6433:01;6663:0;6714:0;6558:0;6612:0;6725:01;6819:0;6870:0;6\
    776:0;6827:01;6904:0;6990:0;6991:1;6935:0;6964:0;6992:1;6516:00;6452:100;6452:00;6365:00;6\
    572:00;6675:00;6738:100;6738:00;6625:00;6878:00;6837:100;6837:00;6786:00;6911:00;6941:00;6\
    993:;6994:;6994:1;6968:00;6995:;6996:;6996:1;6997:;6998:;6999:;7000:;7001:;7001:1;7002:;70\
    03:;7004:;7004:1;7005:;7006:;7007:;7008:;7009:;7010:;7010:1;7011:"
/-- The recorded number of reversed routes for row 149. -/
def RouteRow149Reversals : ℕ :=
    (certificateNumeral% "218549833523873259737148606213822894486886877761811528887606153605631\
    0160384778567679")

/-- The route validity condition for a column of row 149. -/
abbrev RouteRow149Check (j : Fin 302) : Prop :=
  let route := (RouteRow149[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow149Reversals j.val == 1)
    (149, 0 + j.val) = true

theorem RouteRow149OK : ∀ j : Fin 302, RouteRow149Check j :=
  Scan338345.checkRow (w := 302) RouteRow149 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow149Reversals j == 1)
    (149, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 150. -/
def RouteRow150 : Array (Route 2) := doubleRoutes% "99:;165:10;168:0;182:100;290:;314:10;424:;\
    617:;490:10;683:10;493:0;686:0;507:100;700:100;774:;864:;984:;888:10;1008:10;1107:;1290:;1\
    515:;1783:;1516:1;1784:1;2004:;2173:;2339:;2502:;2662:;2819:;2973:;3124:;3303:;3304:1;3495\
    :;3636:;3774:;3909:;4041:;1585:10;1851:10;1173:10;1355:10;2066:10;2234:10;1621:000;1887:00\
    0;2876:10;3029:10;2399:10;2561:10;2720:10;3361:10;3179:10;3548:10;3397:000;3688:10;4090:10\
    \x3b3825:10;3959:10;4194:;4244:10;4388:;4436:10;4574:;4752:;4620:10;4796:10;4922:;4964:10;\
    5084:;5124:10;5236:;5313:;5455:;5350:10;5490:10;1588:0;1854:0;2069:0;2237:0;1176:0;1358:0;\
    1624:01;1890:01;2879:0;3032:0;2402:0;2564:0;2723:0;3364:0;3551:0;3182:0;3400:01;3691:0;409\
    3:0;3828:0;3962:0;4195:1;4389:1;4247:0;4439:0;4575:1;4753:1;4623:0;4799:0;4923:1;5085:1;49\
    67:0;5127:0;5237:1;5314:1;5456:1;5353:0;5493:0;5582:;5680:;5681:1;5630:100;5763:;5823:;588\
    7:;5888:1;5965:;6049:;6050:1;6006:100;6121:;6171:;6219:;6269:;6270:1;6333:;6401:;6402:1;64\
    89:;6547:;6602:;6654:;6705:;6706:1;6770:;6813:;6814:1;6867:;6902:;6934:;6963:;6989:;7012:;\
    7013:;2083:100;2251:100;1641:100;1907:100;1642:00;1908:00;1190:100;1372:100;2416:100;2578:\
    100;2893:100;3046:100;2737:100;3565:100;3417:100;3418:00;3196:100;3705:100;3842:100;4107:1\
    00;3976:100;5705:10;5613:10;5616:0;5720:000;5844:10;5909:10;5785:10;5924:000;6068:10;5989:\
    10;5992:0;6083:000;6138:10;6234:10;6284:10;6187:10;6299:000;4470:000;4280:000;4490:100;430\
    0:100;4672:100;4652:000;4826:000;4846:100;5150:000;4992:000;5170:100;5012:100;5256:000;539\
    3:100;5373:000;5511:000;5531:100;6417:10;6349:10;6502:10;6434:000;6664:10;6715:10;6559:10;\
    6613:10;6726:000;6820:10;6777:10;6871:10;6828:000;6905:10;6991:10;7014:;6936:10;6965:10;70\
    15:;4473:01;4491:00;4283:01;4301:00;4673:00;4655:01;4829:01;4847:00;5153:01;5171:00;4995:0\
    1;5013:00;5259:01;5394:00;5376:01;5514:01;5532:00;6420:0;6505:0;6352:0;6437:01;6667:0;6718\
    :0;6562:0;6616:0;6729:01;6823:0;6874:0;6780:0;6831:01;6908:0;6992:0;7015:0;6939:0;6967:0;7\
    016:;6517:100;6453:100;6454:00;6366:100;6573:100;6676:100;6739:100;6740:00;6626:100;6879:1\
    00;6838:100;6839:00;6787:100;6912:100;6942:100;6994:100;7017:;7018:;6969:100;7019:;7020:;7\
    021:;7022:;7023:;7024:;7025:;7026:;7027:;7028:;7029:;7030:;7031:;7032:;7033:;7034:;7035:;7\
    036:;7037:;7038:;7039:"
/-- The recorded number of reversed routes for row 150. -/
def RouteRow150Reversals : ℕ :=
    (certificateNumeral% "242833240993530568387119382816893881728489155530337820573996644090630\
    5535394090844159")

/-- The route validity condition for a column of row 150. -/
abbrev RouteRow150Check (j : Fin 302) : Prop :=
  let route := (RouteRow150[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow150Reversals j.val == 1)
    (150, 0 + j.val) = true

theorem RouteRow150OK : ∀ j : Fin 302, RouteRow150Check j :=
  Scan338345.checkRow (w := 302) RouteRow150 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow150Reversals j == 1)
    (150, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 281. -/
def RouteRow281 : Array (Route 2) := doubleRoutes% "184:;185:10;185:0;186:00;317:;318:0;509:;7\
    02:;510:10;703:10;510:0;703:0;511:00;704:00;775:;891:;1011:;892:0;1012:0;1192:;1374:;1644:\
    \x3b1910:;1644:1;1910:1;2085:;2253:;2418:;2580:;2739:;2895:;3048:;3198:;3420:;3420:1;3567:\
    \x3b3707:;3844:;3978:;4109:;1645:10;1911:10;1193:10;1375:10;2086:10;2254:10;1646:000;1912:\
    000;2896:10;3049:10;2419:10;2581:10;2740:10;3421:10;3199:10;3568:10;3422:000;3708:10;4110:\
    10;3845:10;3979:10;4303:;4304:10;4493:;4494:10;4675:;4849:;4676:10;4850:10;5015:;5016:10;5\
    173:;5174:10;5260:;5396:;5534:;5397:10;5535:10;1645:0;1911:0;2086:0;2254:0;1193:0;1375:0;1\
    646:01;1912:01;2896:0;3049:0;2419:0;2581:0;2740:0;3421:0;3568:0;3199:0;3422:01;3708:0;4110\
    :0;3845:0;3979:0;4303:1;4493:1;4304:0;4494:0;4675:1;4849:1;4676:0;4850:0;5015:1;5173:1;501\
    6:0;5174:0;5260:1;5396:1;5534:1;5397:0;5535:0;5632:;5723:;5723:1;5634:00;5788:;5847:;5927:\
    \x3b5927:1;6008:;6086:;6086:1;6010:00;6141:;6190:;6237:;6302:;6302:1;6368:;6456:;6456:1;65\
    19:;6575:;6628:;6678:;6742:;6742:1;6789:;6841:;6841:1;6881:;6914:;6944:;6971:;6995:;7019:;\
    7019:1;2087:00;2255:00;1647:100;1913:100;1647:00;1913:00;1194:00;1376:00;2420:00;2582:00;2\
    897:00;3050:00;2741:00;3569:00;3423:100;3423:00;3200:00;3709:00;3846:00;4111:00;3980:00;57\
    24:0;5633:10;5633:0;5725:01;5848:0;5928:0;5789:0;5929:01;6087:0;6009:10;6009:0;6088:01;614\
    2:0;6238:0;6303:0;6191:0;6304:01;4495:000;4305:000;4496:100;4306:100;4678:100;4677:000;485\
    1:000;4852:100;5175:000;5017:000;5176:100;5018:100;5261:000;5399:100;5398:000;5536:000;553\
    7:100;6457:10;6369:10;6520:10;6458:000;6679:10;6743:10;6576:10;6629:10;6744:000;6842:10;67\
    90:10;6882:10;6843:000;6915:10;6996:10;7020:10;6945:10;6972:10;7021:000;4495:01;4496:00;43\
    05:01;4306:00;4678:00;4677:01;4851:01;4852:00;5175:01;5176:00;5017:01;5018:00;5261:01;5399\
    :00;5398:01;5536:01;5537:00;6457:0;6520:0;6369:0;6458:01;6679:0;6743:0;6576:0;6629:0;6744:\
    01;6842:0;6882:0;6790:0;6843:01;6915:0;6996:0;7020:0;6945:0;6972:0;7021:01;6521:00;6459:10\
    0;6459:00;6370:00;6577:00;6680:00;6745:100;6745:00;6630:00;6883:00;6844:100;6844:00;6791:0\
    0;6916:00;6946:00;6997:00;7022:100;7022:00;6973:00;7040:;7041:;7041:0;7042:;7043:;7044:;70\
    45:;7046:;7046:1;7047:;7048:;7049:;7049:1;7050:;7051:;7052:;7053:;7054:;7055:;7055:1;7056:"
/-- The recorded number of reversed routes for row 281. -/
def RouteRow281Reversals : ℕ :=
    (certificateNumeral% "194266889222572907091946190682351890664240683905213952125181240973890\
    42852052084981759")

/-- The route validity condition for a column of row 281. -/
abbrev RouteRow281Check (j : Fin 302) : Prop :=
  let route := (RouteRow281[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow281Reversals j.val == 1)
    (281, 0 + j.val) = true

theorem RouteRow281OK : ∀ j : Fin 302, RouteRow281Check j :=
  Scan338345.checkRow (w := 302) RouteRow281 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow281Reversals j == 1)
    (281, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 285. -/
def RouteRow285 : Array (Route 2) := doubleRoutes% "187:;189:10;189:0;187:00;319:;321:0;512:;7\
    05:;514:10;707:10;514:0;707:0;512:00;705:00;776:;893:;1013:;895:0;1015:0;1195:;1377:;1648:\
    \x3b1914:;1648:1;1914:1;2088:;2256:;2421:;2583:;2742:;2898:;3051:;3201:;3424:;3424:1;3570:\
    \x3b3710:;3847:;3981:;4112:;1650:10;1916:10;1197:10;1379:10;2090:10;2258:10;1650:000;1916:\
    000;2900:10;3053:10;2423:10;2585:10;2744:10;3426:10;3203:10;3572:10;3426:000;3712:10;4114:\
    10;3849:10;3983:10;4307:;4309:10;4497:;4499:10;4679:;4853:;4681:10;4855:10;5019:;5021:10;5\
    177:;5179:10;5262:;5400:;5538:;5402:10;5540:10;1650:0;1916:0;2090:0;2258:0;1197:0;1379:0;1\
    650:01;1916:01;2900:0;3053:0;2423:0;2585:0;2744:0;3426:0;3572:0;3203:0;3426:01;3712:0;4114\
    :0;3849:0;3983:0;4307:1;4497:1;4309:0;4499:0;4679:1;4853:1;4681:0;4855:0;5019:1;5177:1;502\
    1:0;5179:0;5262:1;5400:1;5538:1;5402:0;5540:0;5635:;5726:;5726:1;5635:00;5790:;5849:;5930:\
    \x3b5930:1;6011:;6089:;6089:1;6011:00;6143:;6192:;6239:;6305:;6305:1;6371:;6460:;6460:1;65\
    22:;6578:;6631:;6681:;6746:;6746:1;6792:;6845:;6845:1;6884:;6917:;6947:;6974:;6998:;7023:;\
    7023:1;2088:00;2256:00;1648:100;1914:100;1648:00;1914:00;1195:00;1377:00;2421:00;2583:00;2\
    898:00;3051:00;2742:00;3570:00;3424:100;3424:00;3201:00;3710:00;3847:00;4112:00;3981:00;57\
    28:0;5637:10;5637:0;5728:01;5851:0;5932:0;5792:0;5932:01;6091:0;6013:10;6013:0;6091:01;614\
    5:0;6241:0;6307:0;6194:0;6307:01;4499:000;4309:000;4497:100;4307:100;4679:100;4681:000;485\
    5:000;4853:100;5179:000;5021:000;5177:100;5019:100;5262:100;5400:100;5402:000;5540:000;553\
    8:100;6462:10;6373:10;6524:10;6462:000;6683:10;6748:10;6580:10;6633:10;6748:000;6847:10;67\
    94:10;6886:10;6847:000;6919:10;7000:10;7025:10;6949:10;6976:10;7025:000;4499:01;4497:00;43\
    09:01;4307:00;4679:00;4681:01;4855:01;4853:00;5179:01;5177:00;5021:01;5019:00;5262:00;5400\
    :00;5402:01;5540:01;5538:00;6462:0;6524:0;6373:0;6462:01;6683:0;6748:0;6580:0;6633:0;6748:\
    01;6847:0;6886:0;6794:0;6847:01;6919:0;7000:0;7025:0;6949:0;6976:0;7025:01;6522:00;6460:10\
    0;6460:00;6371:00;6578:00;6681:00;6746:100;6746:00;6631:00;6884:00;6845:100;6845:00;6792:0\
    0;6917:00;6947:00;6998:00;7023:100;7023:00;6974:00;7043:;7045:10;7045:0;7043:00;7057:;7058\
    :;7059:;7060:;7060:1;7058:00;7061:;7062:;7062:1;7061:00;7063:;7064:;7065:;7066:;7067:;7067\
    :1;7065:00"
/-- The recorded number of reversed routes for row 285. -/
def RouteRow285Reversals : ℕ :=
    (certificateNumeral% "621654045512233302694227810183526050125570188496684646800579971116449\
    37126566671941631")

/-- The route validity condition for a column of row 285. -/
abbrev RouteRow285Check (j : Fin 302) : Prop :=
  let route := (RouteRow285[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow285Reversals j.val == 1)
    (285, 0 + j.val) = true

theorem RouteRow285OK : ∀ j : Fin 302, RouteRow285Check j :=
  Scan338345.checkRow (w := 302) RouteRow285 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow285Reversals j == 1)
    (285, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 286. -/
def RouteRow286 : Array (Route 2) := doubleRoutes% "188:;190:10;190:0;191:00;320:;322:0;513:;7\
    06:;515:10;708:10;515:0;708:0;516:00;709:00;777:;894:;1014:;896:0;1016:0;1196:;1378:;1649:\
    \x3b1915:;1649:1;1915:1;2089:;2257:;2422:;2584:;2743:;2899:;3052:;3202:;3425:;3425:1;3571:\
    \x3b3711:;3848:;3982:;4113:;1651:10;1917:10;1198:10;1380:10;2091:10;2259:10;1652:000;1918:\
    000;2901:10;3054:10;2424:10;2586:10;2745:10;3427:10;3204:10;3573:10;3428:000;3713:10;4115:\
    10;3850:10;3984:10;4308:;4310:10;4498:;4500:10;4680:;4854:;4682:10;4856:10;5020:;5022:10;5\
    178:;5180:10;5263:;5401:;5539:;5403:10;5541:10;1651:0;1917:0;2091:0;2259:0;1198:0;1380:0;1\
    652:01;1918:01;2901:0;3054:0;2424:0;2586:0;2745:0;3427:0;3573:0;3204:0;3428:01;3713:0;4115\
    :0;3850:0;3984:0;4308:1;4498:1;4310:0;4500:0;4680:1;4854:1;4682:0;4856:0;5020:1;5178:1;502\
    2:0;5180:0;5263:1;5401:1;5539:1;5403:0;5541:0;5636:;5727:;5727:1;5639:00;5791:;5850:;5931:\
    \x3b5931:1;6012:;6090:;6090:1;6015:00;6144:;6193:;6240:;6306:;6306:1;6372:;6461:;6461:1;65\
    23:;6579:;6632:;6682:;6747:;6747:1;6793:;6846:;6846:1;6885:;6918:;6948:;6975:;6999:;7024:;\
    7024:1;2092:00;2260:00;1653:100;1919:100;1653:00;1919:00;1199:00;1381:00;2425:00;2587:00;2\
    902:00;3055:00;2746:00;3574:00;3429:100;3429:00;3205:00;3714:00;3851:00;4116:00;3985:00;57\
    29:0;5638:10;5638:0;5730:01;5852:0;5933:0;5793:0;5934:01;6092:0;6014:10;6014:0;6093:01;614\
    6:0;6242:0;6308:0;6195:0;6309:01;4501:000;4311:000;4502:100;4312:100;4684:100;4683:000;485\
    7:000;4858:100;5181:000;5023:000;5182:100;5024:100;5264:000;5405:100;5404:000;5542:000;554\
    3:100;6463:10;6374:10;6525:10;6464:000;6684:10;6749:10;6581:10;6634:10;6750:000;6848:10;67\
    95:10;6887:10;6849:000;6920:10;7001:10;7026:10;6950:10;6977:10;7027:000;4501:01;4502:00;43\
    11:01;4312:00;4684:00;4683:01;4857:01;4858:00;5181:01;5182:00;5023:01;5024:00;5264:01;5405\
    :00;5404:01;5542:01;5543:00;6463:0;6525:0;6374:0;6464:01;6684:0;6749:0;6581:0;6634:0;6750:\
    01;6848:0;6887:0;6795:0;6849:01;6920:0;7001:0;7026:0;6950:0;6977:0;7027:01;6526:00;6465:10\
    0;6465:00;6375:00;6582:00;6685:00;6751:100;6751:00;6635:00;6888:00;6850:100;6850:00;6796:0\
    0;6921:00;6951:00;7002:00;7028:100;7028:00;6978:00;7044:;7046:10;7046:0;7047:00;7058:;7068\
    :;7060:0;7069:;7069:0;7070:;7071:;7072:;7072:1;7073:;7074:;7075:;7076:;7077:;7078:;7078:1;\
    7079:"
/-- The recorded number of reversed routes for row 286. -/
def RouteRow286Reversals : ℕ :=
    (certificateNumeral% "136763890012691326592730118240375731027625441469270622296127593645618\
    8616784466782715903")

/-- The route validity condition for a column of row 286. -/
abbrev RouteRow286Check (j : Fin 302) : Prop :=
  let route := (RouteRow286[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow286Reversals j.val == 1)
    (286, 0 + j.val) = true

theorem RouteRow286OK : ∀ j : Fin 302, RouteRow286Check j :=
  Scan338345.checkRow (w := 302) RouteRow286 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow286Reversals j == 1)
    (286, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 291. -/
def RouteRow291 : Array (Route 2) := doubleRoutes% "192:;193:10;193:0;194:00;323:;324:0;517:;7\
    10:;518:10;711:10;518:0;711:0;519:00;712:00;778:;897:;1017:;898:0;1018:0;1200:;1382:;1654:\
    \x3b1920:;1654:1;1920:1;2093:;2261:;2426:;2588:;2747:;2903:;3056:;3206:;3430:;3430:1;3575:\
    \x3b3715:;3852:;3986:;4117:;1655:10;1921:10;1201:10;1383:10;2094:10;2262:10;1656:000;1922:\
    000;2904:10;3057:10;2427:10;2589:10;2748:10;3431:10;3207:10;3576:10;3432:000;3716:10;4118:\
    10;3853:10;3987:10;4313:;4314:10;4503:;4504:10;4685:;4859:;4686:10;4860:10;5025:;5026:10;5\
    183:;5184:10;5265:;5406:;5544:;5407:10;5545:10;1655:0;1921:0;2094:0;2262:0;1201:0;1383:0;1\
    656:01;1922:01;2904:0;3057:0;2427:0;2589:0;2748:0;3431:0;3576:0;3207:0;3432:01;3716:0;4118\
    :0;3853:0;3987:0;4313:1;4503:1;4314:0;4504:0;4685:1;4859:1;4686:0;4860:0;5025:1;5183:1;502\
    6:0;5184:0;5265:1;5406:1;5544:1;5407:0;5545:0;5640:;5731:;5731:1;5642:00;5794:;5853:;5935:\
    \x3b5935:1;6016:;6094:;6094:1;6018:00;6147:;6196:;6243:;6310:;6310:1;6376:;6466:;6466:1;65\
    27:;6583:;6636:;6686:;6752:;6752:1;6797:;6851:;6851:1;6889:;6922:;6952:;6979:;7003:;7029:;\
    7029:1;2095:00;2263:00;1657:100;1923:100;1657:00;1923:00;1202:00;1384:00;2428:00;2590:00;2\
    905:00;3058:00;2749:00;3577:00;3433:100;3433:00;3208:00;3717:00;3854:00;4119:00;3988:00;57\
    32:0;5641:10;5641:0;5733:01;5854:0;5936:0;5795:0;5937:01;6095:0;6017:10;6017:0;6096:01;614\
    8:0;6244:0;6311:0;6197:0;6312:01;4505:000;4315:000;4506:100;4316:100;4688:100;4687:000;486\
    1:000;4862:100;5185:000;5027:000;5186:100;5028:100;5266:000;5409:100;5408:000;5546:000;554\
    7:100;6467:10;6377:10;6528:10;6468:000;6687:10;6753:10;6584:10;6637:10;6754:000;6852:10;67\
    98:10;6890:10;6853:000;6923:10;7004:10;7030:10;6953:10;6980:10;7031:000;4505:01;4506:00;43\
    15:01;4316:00;4688:00;4687:01;4861:01;4862:00;5185:01;5186:00;5027:01;5028:00;5266:01;5409\
    :00;5408:01;5546:01;5547:00;6467:0;6528:0;6377:0;6468:01;6687:0;6753:0;6584:0;6637:0;6754:\
    01;6852:0;6890:0;6798:0;6853:01;6923:0;7004:0;7030:0;6953:0;6980:0;7031:01;6529:00;6469:10\
    0;6469:00;6378:00;6585:00;6688:00;6755:100;6755:00;6638:00;6891:00;6854:100;6854:00;6799:0\
    0;6924:00;6954:00;7005:00;7032:100;7032:00;6981:00;7048:;7049:10;7049:0;7050:00;7061:;7071\
    :;7062:0;7072:10;7072:0;7073:00;7080:;7081:;7081:0;7082:;7083:;7084:;7085:;7086:;7087:;708\
    7:1;7088:"
/-- The recorded number of reversed routes for row 291. -/
def RouteRow291Reversals : ℕ :=
    (certificateNumeral% "198929294563914656862152899258728336040182460318939086976185590757263\
    79880501335021322239")

/-- The route validity condition for a column of row 291. -/
abbrev RouteRow291Check (j : Fin 302) : Prop :=
  let route := (RouteRow291[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow291Reversals j.val == 1)
    (291, 0 + j.val) = true

theorem RouteRow291OK : ∀ j : Fin 302, RouteRow291Check j :=
  Scan338345.checkRow (w := 302) RouteRow291 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow291Reversals j == 1)
    (291, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end

section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

/-- The flag-action routes for row index 295. -/
def RouteRow295 : Array (Route 2) := doubleRoutes% "195:;195:10;195:0;195:00;325:;325:0;520:;7\
    13:;520:10;713:10;520:0;713:0;520:00;713:00;779:;899:;1019:;899:0;1019:0;1203:;1385:;1658:\
    \x3b1924:;1658:1;1924:1;2096:;2264:;2429:;2591:;2750:;2906:;3059:;3209:;3434:;3434:1;3578:\
    \x3b3718:;3855:;3989:;4120:;1658:10;1924:10;1203:10;1385:10;2096:10;2264:10;1658:000;1924:\
    000;2906:10;3059:10;2429:10;2591:10;2750:10;3434:10;3209:10;3578:10;3434:000;3718:10;4120:\
    10;3855:10;3989:10;4317:;4317:10;4507:;4507:10;4689:;4863:;4689:10;4863:10;5029:;5029:10;5\
    187:;5187:10;5267:;5410:;5548:;5410:10;5548:10;1658:0;1924:0;2096:0;2264:0;1203:0;1385:0;1\
    658:01;1924:01;2906:0;3059:0;2429:0;2591:0;2750:0;3434:0;3578:0;3209:0;3434:01;3718:0;4120\
    :0;3855:0;3989:0;4317:1;4507:1;4317:0;4507:0;4689:1;4863:1;4689:0;4863:0;5029:1;5187:1;502\
    9:0;5187:0;5267:0;5410:1;5548:1;5410:0;5548:0;5643:;5734:;5734:1;5643:00;5796:;5855:;5938:\
    \x3b5938:1;6019:;6097:;6097:1;6019:00;6149:;6198:;6245:;6313:;6313:1;6379:;6470:;6470:1;65\
    30:;6586:;6639:;6689:;6756:;6756:1;6800:;6855:;6855:1;6892:;6925:;6955:;6982:;7006:;7033:;\
    7033:1;2096:00;2264:00;1658:100;1924:100;1658:00;1924:00;1203:00;1385:00;2429:00;2591:00;2\
    906:00;3059:00;2750:00;3578:00;3434:100;3434:00;3209:00;3718:00;3855:00;4120:00;3989:00;57\
    34:0;5643:10;5643:0;5734:01;5855:0;5938:0;5796:0;5938:01;6097:0;6019:10;6019:0;6097:01;614\
    9:0;6245:0;6313:0;6198:0;6313:01;4507:000;4317:000;4507:100;4317:100;4689:100;4689:000;486\
    3:000;4863:100;5187:000;5029:000;5187:100;5029:100;5267:000;5410:100;5410:000;5548:000;554\
    8:100;6470:10;6379:10;6530:10;6470:000;6689:10;6756:10;6586:10;6639:10;6756:000;6855:10;68\
    00:10;6892:10;6855:000;6925:10;7006:10;7033:10;6955:10;6982:10;7033:000;4507:01;4507:00;43\
    17:01;4317:00;4689:00;4689:01;4863:01;4863:00;5187:01;5187:00;5029:01;5029:00;5267:00;5410\
    :00;5410:01;5548:01;5548:00;6470:0;6530:0;6379:0;6470:01;6689:0;6756:0;6586:0;6639:0;6756:\
    01;6855:0;6892:0;6800:0;6855:01;6925:0;7006:0;7033:0;6955:0;6982:0;7033:01;6530:00;6470:10\
    0;6470:00;6379:00;6586:00;6689:00;6756:100;6756:00;6639:00;6892:00;6855:100;6855:00;6800:0\
    0;6925:00;6955:00;7006:00;7033:100;7033:00;6982:00;7051:;7051:10;7051:0;7051:00;7063:;7074\
    :;7063:0;7074:10;7074:0;7074:00;7083:;7083:10;7083:0;7083:00;7089:;7090:;7091:;7090:0;7091\
    :10;7091:0;7091:00"
/-- The recorded number of reversed routes for row 295. -/
def RouteRow295Reversals : ℕ :=
    (certificateNumeral% "636573742604526901958889277627930675328583873020605078323793890423244\
    15617604272068231167")

/-- The route validity condition for a column of row 295. -/
abbrev RouteRow295Check (j : Fin 302) : Prop :=
  let route := (RouteRow295[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow295Reversals j.val == 1)
    (295, 0 + j.val) = true

theorem RouteRow295OK : ∀ j : Fin 302, RouteRow295Check j :=
  Scan338345.checkRow (w := 302) RouteRow295 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow295Reversals j == 1)
    (295, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 296. -/
def RouteRow296 : Array (Route 2) := doubleRoutes% "196:;198:10;198:0;196:00;326:;328:0;521:;7\
    14:;523:10;716:10;523:0;716:0;521:00;714:00;780:;900:;1020:;902:0;1022:0;1204:;1386:;1659:\
    \x3b1925:;1659:1;1925:1;2097:;2265:;2430:;2592:;2751:;2907:;3060:;3210:;3435:;3435:1;3579:\
    \x3b3719:;3856:;3990:;4121:;1661:10;1927:10;1206:10;1388:10;2099:10;2267:10;1661:000;1927:\
    000;2909:10;3062:10;2432:10;2594:10;2753:10;3437:10;3212:10;3581:10;3437:000;3721:10;4123:\
    10;3858:10;3992:10;4318:;4320:10;4508:;4510:10;4690:;4864:;4692:10;4866:10;5030:;5032:10;5\
    188:;5190:10;5268:;5411:;5549:;5413:10;5551:10;1661:0;1927:0;2099:0;2267:0;1206:0;1388:0;1\
    661:01;1927:01;2909:0;3062:0;2432:0;2594:0;2753:0;3437:0;3581:0;3212:0;3437:01;3721:0;4123\
    :0;3858:0;3992:0;4318:1;4508:1;4320:0;4510:0;4690:1;4864:1;4692:0;4866:0;5030:1;5188:1;503\
    2:0;5190:0;5268:1;5411:1;5549:1;5413:0;5551:0;5644:;5735:;5735:1;5644:00;5797:;5856:;5939:\
    \x3b5939:1;6020:;6098:;6098:1;6020:00;6150:;6199:;6246:;6314:;6314:1;6380:;6471:;6471:1;65\
    31:;6587:;6640:;6690:;6757:;6757:1;6801:;6856:;6856:1;6893:;6926:;6956:;6983:;7007:;7034:;\
    7034:1;2097:00;2265:00;1659:100;1925:100;1659:00;1925:00;1204:00;1386:00;2430:00;2592:00;2\
    907:00;3060:00;2751:00;3579:00;3435:100;3435:00;3210:00;3719:00;3856:00;4121:00;3990:00;57\
    37:0;5646:10;5646:0;5737:01;5858:0;5941:0;5799:0;5941:01;6100:0;6022:10;6022:0;6100:01;615\
    2:0;6248:0;6316:0;6201:0;6316:01;4510:000;4320:000;4508:100;4318:100;4690:100;4692:000;486\
    6:000;4864:100;5190:000;5032:000;5188:100;5030:100;5268:100;5411:100;5413:000;5551:000;554\
    9:100;6473:10;6382:10;6533:10;6473:000;6692:10;6759:10;6589:10;6642:10;6759:000;6858:10;68\
    03:10;6895:10;6858:000;6928:10;7009:10;7036:10;6958:10;6985:10;7036:000;4510:01;4508:00;43\
    20:01;4318:00;4690:00;4692:01;4866:01;4864:00;5190:01;5188:00;5032:01;5030:00;5268:00;5411\
    :00;5413:01;5551:01;5549:00;6473:0;6533:0;6382:0;6473:01;6692:0;6759:0;6589:0;6642:0;6759:\
    01;6858:0;6895:0;6803:0;6858:01;6928:0;7009:0;7036:0;6958:0;6985:0;7036:01;6531:00;6471:10\
    0;6471:00;6380:00;6587:00;6690:00;6757:100;6757:00;6640:00;6893:00;6856:100;6856:00;6801:0\
    0;6926:00;6956:00;7007:00;7034:100;7034:00;6983:00;7052:;7054:10;7054:0;7052:00;7064:;7075\
    :;7066:0;7077:10;7077:0;7075:00;7084:;7086:10;7086:0;7084:00;7090:;7092:;7093:;7094:;7095:\
    \x3b7095:1;7093:00"
/-- The recorded number of reversed routes for row 296. -/
def RouteRow296Reversals : ℕ :=
    (certificateNumeral% "127314748520905380391777855525586135065716774604121015664758778084648\
    831235208544136462335")

/-- The route validity condition for a column of row 296. -/
abbrev RouteRow296Check (j : Fin 302) : Prop :=
  let route := (RouteRow296[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow296Reversals j.val == 1)
    (296, 0 + j.val) = true

theorem RouteRow296OK : ∀ j : Fin 302, RouteRow296Check j :=
  Scan338345.checkRow (w := 302) RouteRow296 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow296Reversals j == 1)
    (296, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 297. -/
def RouteRow297 : Array (Route 2) := doubleRoutes% "197:;199:10;199:0;200:00;327:;329:0;522:;7\
    15:;524:10;717:10;524:0;717:0;525:00;718:00;781:;901:;1021:;903:0;1023:0;1205:;1387:;1660:\
    \x3b1926:;1660:1;1926:1;2098:;2266:;2431:;2593:;2752:;2908:;3061:;3211:;3436:;3436:1;3580:\
    \x3b3720:;3857:;3991:;4122:;1662:10;1928:10;1207:10;1389:10;2100:10;2268:10;1663:000;1929:\
    000;2910:10;3063:10;2433:10;2595:10;2754:10;3438:10;3213:10;3582:10;3439:000;3722:10;4124:\
    10;3859:10;3993:10;4319:;4321:10;4509:;4511:10;4691:;4865:;4693:10;4867:10;5031:;5033:10;5\
    189:;5191:10;5269:;5412:;5550:;5414:10;5552:10;1662:0;1928:0;2100:0;2268:0;1207:0;1389:0;1\
    663:01;1929:01;2910:0;3063:0;2433:0;2595:0;2754:0;3438:0;3582:0;3213:0;3439:01;3722:0;4124\
    :0;3859:0;3993:0;4319:1;4509:1;4321:0;4511:0;4691:1;4865:1;4693:0;4867:0;5031:1;5189:1;503\
    3:0;5191:0;5269:1;5412:1;5550:1;5414:0;5552:0;5645:;5736:;5736:1;5648:00;5798:;5857:;5940:\
    \x3b5940:1;6021:;6099:;6099:1;6024:00;6151:;6200:;6247:;6315:;6315:1;6381:;6472:;6472:1;65\
    32:;6588:;6641:;6691:;6758:;6758:1;6802:;6857:;6857:1;6894:;6927:;6957:;6984:;7008:;7035:;\
    7035:1;2101:00;2269:00;1664:100;1930:100;1664:00;1930:00;1208:00;1390:00;2434:00;2596:00;2\
    911:00;3064:00;2755:00;3583:00;3440:100;3440:00;3214:00;3723:00;3860:00;4125:00;3994:00;57\
    38:0;5647:10;5647:0;5739:01;5859:0;5942:0;5800:0;5943:01;6101:0;6023:10;6023:0;6102:01;615\
    3:0;6249:0;6317:0;6202:0;6318:01;4512:000;4322:000;4513:100;4323:100;4695:100;4694:000;486\
    8:000;4869:100;5192:000;5034:000;5193:100;5035:100;5270:000;5416:100;5415:000;5553:000;555\
    4:100;6474:10;6383:10;6534:10;6475:000;6693:10;6760:10;6590:10;6643:10;6761:000;6859:10;68\
    04:10;6896:10;6860:000;6929:10;7010:10;7037:10;6959:10;6986:10;7038:000;4512:01;4513:00;43\
    22:01;4323:00;4695:00;4694:01;4868:01;4869:00;5192:01;5193:00;5034:01;5035:00;5270:01;5416\
    :00;5415:01;5553:01;5554:00;6474:0;6534:0;6383:0;6475:01;6693:0;6760:0;6590:0;6643:0;6761:\
    01;6859:0;6896:0;6804:0;6860:01;6929:0;7010:0;7037:0;6959:0;6986:0;7038:01;6535:00;6476:10\
    0;6476:00;6384:00;6591:00;6694:00;6762:100;6762:00;6644:00;6897:00;6861:100;6861:00;6805:0\
    0;6930:00;6960:00;7011:00;7039:100;7039:00;6987:00;7053:;7055:10;7055:0;7056:00;7065:;7076\
    :;7067:0;7078:10;7078:0;7079:00;7085:;7087:10;7087:0;7088:00;7091:;7093:;7096:;7095:0;7097\
    :;7097:0;7098:"
/-- The recorded number of reversed routes for row 297. -/
def RouteRow297Reversals : ℕ :=
    (certificateNumeral% "280092446745991836861911282156289497144576904129066234462469311786227\
    4287174587971002171391")

/-- The route validity condition for a column of row 297. -/
abbrev RouteRow297Check (j : Fin 302) : Prop :=
  let route := (RouteRow297[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow297Reversals j.val == 1)
    (297, 0 + j.val) = true

theorem RouteRow297OK : ∀ j : Fin 302, RouteRow297Check j :=
  Scan338345.checkRow (w := 302) RouteRow297 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow297Reversals j == 1)
    (297, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block342
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block342 -/
section
/- EN.Certificate.ReplayFlagActions.Block342.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block342



open EN.Certificate.ReplayGluingRows.Block342 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 302) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 302) :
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
theorem RouteRow004Valid (j : Fin 302) :
    let route := (RouteRow004[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 4, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow004OK j
  unfold RouteRow004Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow004[j.val]?.getD default)
    (packedImage 1 RouteRow004Reversals j.val == 1)
    (blockIndex 4, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 4 (by decide)] using hk)
theorem RouteRow006Valid (j : Fin 302) :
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
theorem RouteRow007Valid (j : Fin 302) :
    let route := (RouteRow007[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 7, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow007OK j
  unfold RouteRow007Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow007[j.val]?.getD default)
    (packedImage 1 RouteRow007Reversals j.val == 1)
    (blockIndex 7, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 7 (by decide)] using hk)
theorem RouteRow014Valid (j : Fin 302) :
    let route := (RouteRow014[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 14, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow014OK j
  unfold RouteRow014Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow014[j.val]?.getD default)
    (packedImage 1 RouteRow014Reversals j.val == 1)
    (blockIndex 14, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 14 (by decide)] using hk)
theorem RouteRow015Valid (j : Fin 302) :
    let route := (RouteRow015[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 15, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow015OK j
  unfold RouteRow015Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow015[j.val]?.getD default)
    (packedImage 1 RouteRow015Reversals j.val == 1)
    (blockIndex 15, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 15 (by decide)] using hk)
theorem RouteRow016Valid (j : Fin 302) :
    let route := (RouteRow016[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 16, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow016OK j
  unfold RouteRow016Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow016[j.val]?.getD default)
    (packedImage 1 RouteRow016Reversals j.val == 1)
    (blockIndex 16, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 16 (by decide)] using hk)
theorem RouteRow019Valid (j : Fin 302) :
    let route := (RouteRow019[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 19, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow019OK j
  unfold RouteRow019Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow019[j.val]?.getD default)
    (packedImage 1 RouteRow019Reversals j.val == 1)
    (blockIndex 19, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 19 (by decide)] using hk)
theorem RouteRow020Valid (j : Fin 302) :
    let route := (RouteRow020[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 20, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow020OK j
  unfold RouteRow020Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow020[j.val]?.getD default)
    (packedImage 1 RouteRow020Reversals j.val == 1)
    (blockIndex 20, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 20 (by decide)] using hk)
theorem RouteRow021Valid (j : Fin 302) :
    let route := (RouteRow021[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 21, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow021OK j
  unfold RouteRow021Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow021[j.val]?.getD default)
    (packedImage 1 RouteRow021Reversals j.val == 1)
    (blockIndex 21, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 21 (by decide)] using hk)
theorem RouteRow022Valid (j : Fin 302) :
    let route := (RouteRow022[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 22, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow022OK j
  unfold RouteRow022Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow022[j.val]?.getD default)
    (packedImage 1 RouteRow022Reversals j.val == 1)
    (blockIndex 22, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 22 (by decide)] using hk)
theorem RouteRow025Valid (j : Fin 302) :
    let route := (RouteRow025[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 25, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow025OK j
  unfold RouteRow025Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow025[j.val]?.getD default)
    (packedImage 1 RouteRow025Reversals j.val == 1)
    (blockIndex 25, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 25 (by decide)] using hk)
theorem RouteRow026Valid (j : Fin 302) :
    let route := (RouteRow026[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 26, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow026OK j
  unfold RouteRow026Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow026[j.val]?.getD default)
    (packedImage 1 RouteRow026Reversals j.val == 1)
    (blockIndex 26, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 26 (by decide)] using hk)
theorem RouteRow027Valid (j : Fin 302) :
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
theorem RouteRow028Valid (j : Fin 302) :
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
theorem RouteRow029Valid (j : Fin 302) :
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
theorem RouteRow030Valid (j : Fin 302) :
    let route := (RouteRow030[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 30, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow030OK j
  unfold RouteRow030Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow030[j.val]?.getD default)
    (packedImage 1 RouteRow030Reversals j.val == 1)
    (blockIndex 30, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 30 (by decide)] using hk)
theorem RouteRow031Valid (j : Fin 302) :
    let route := (RouteRow031[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 31, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow031OK j
  unfold RouteRow031Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow031[j.val]?.getD default)
    (packedImage 1 RouteRow031Reversals j.val == 1)
    (blockIndex 31, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 31 (by decide)] using hk)
theorem RouteRow032Valid (j : Fin 302) :
    let route := (RouteRow032[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 32, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow032OK j
  unfold RouteRow032Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow032[j.val]?.getD default)
    (packedImage 1 RouteRow032Reversals j.val == 1)
    (blockIndex 32, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 32 (by decide)] using hk)
theorem RouteRow033Valid (j : Fin 302) :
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
theorem RouteRow035Valid (j : Fin 302) :
    let route := (RouteRow035[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 35, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow035OK j
  unfold RouteRow035Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow035[j.val]?.getD default)
    (packedImage 1 RouteRow035Reversals j.val == 1)
    (blockIndex 35, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 35 (by decide)] using hk)
theorem RouteRow036Valid (j : Fin 302) :
    let route := (RouteRow036[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 36, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow036OK j
  unfold RouteRow036Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow036[j.val]?.getD default)
    (packedImage 1 RouteRow036Reversals j.val == 1)
    (blockIndex 36, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 36 (by decide)] using hk)
theorem RouteRow037Valid (j : Fin 302) :
    let route := (RouteRow037[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 37, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow037OK j
  unfold RouteRow037Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow037[j.val]?.getD default)
    (packedImage 1 RouteRow037Reversals j.val == 1)
    (blockIndex 37, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 37 (by decide)] using hk)
theorem RouteRow038Valid (j : Fin 302) :
    let route := (RouteRow038[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 38, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow038OK j
  unfold RouteRow038Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow038[j.val]?.getD default)
    (packedImage 1 RouteRow038Reversals j.val == 1)
    (blockIndex 38, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 38 (by decide)] using hk)
theorem RouteRow039Valid (j : Fin 302) :
    let route := (RouteRow039[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 39, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow039OK j
  unfold RouteRow039Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow039[j.val]?.getD default)
    (packedImage 1 RouteRow039Reversals j.val == 1)
    (blockIndex 39, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 39 (by decide)] using hk)
theorem RouteRow061Valid (j : Fin 302) :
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
theorem RouteRow063Valid (j : Fin 302) :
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
theorem RouteRow065Valid (j : Fin 302) :
    let route := (RouteRow065[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 65, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow065OK j
  unfold RouteRow065Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow065[j.val]?.getD default)
    (packedImage 1 RouteRow065Reversals j.val == 1)
    (blockIndex 65, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 65 (by decide)] using hk)
theorem RouteRow066Valid (j : Fin 302) :
    let route := (RouteRow066[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 66, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow066OK j
  unfold RouteRow066Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow066[j.val]?.getD default)
    (packedImage 1 RouteRow066Reversals j.val == 1)
    (blockIndex 66, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 66 (by decide)] using hk)
theorem RouteRow069Valid (j : Fin 302) :
    let route := (RouteRow069[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 69, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow069OK j
  unfold RouteRow069Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow069[j.val]?.getD default)
    (packedImage 1 RouteRow069Reversals j.val == 1)
    (blockIndex 69, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 69 (by decide)] using hk)
theorem RouteRow071Valid (j : Fin 302) :
    let route := (RouteRow071[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 71, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow071OK j
  unfold RouteRow071Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow071[j.val]?.getD default)
    (packedImage 1 RouteRow071Reversals j.val == 1)
    (blockIndex 71, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 71 (by decide)] using hk)
theorem RouteRow073Valid (j : Fin 302) :
    let route := (RouteRow073[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 73, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow073OK j
  unfold RouteRow073Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow073[j.val]?.getD default)
    (packedImage 1 RouteRow073Reversals j.val == 1)
    (blockIndex 73, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 73 (by decide)] using hk)
theorem RouteRow074Valid (j : Fin 302) :
    let route := (RouteRow074[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 74, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow074OK j
  unfold RouteRow074Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow074[j.val]?.getD default)
    (packedImage 1 RouteRow074Reversals j.val == 1)
    (blockIndex 74, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 74 (by decide)] using hk)
theorem RouteRow075Valid (j : Fin 302) :
    let route := (RouteRow075[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 75, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow075OK j
  unfold RouteRow075Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow075[j.val]?.getD default)
    (packedImage 1 RouteRow075Reversals j.val == 1)
    (blockIndex 75, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 75 (by decide)] using hk)
theorem RouteRow116Valid (j : Fin 302) :
    let route := (RouteRow116[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 116, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow116OK j
  unfold RouteRow116Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow116[j.val]?.getD default)
    (packedImage 1 RouteRow116Reversals j.val == 1)
    (blockIndex 116, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 116 (by decide)] using hk)
theorem RouteRow117Valid (j : Fin 302) :
    let route := (RouteRow117[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 117, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow117OK j
  unfold RouteRow117Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow117[j.val]?.getD default)
    (packedImage 1 RouteRow117Reversals j.val == 1)
    (blockIndex 117, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 117 (by decide)] using hk)
theorem RouteRow120Valid (j : Fin 302) :
    let route := (RouteRow120[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 120, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow120OK j
  unfold RouteRow120Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow120[j.val]?.getD default)
    (packedImage 1 RouteRow120Reversals j.val == 1)
    (blockIndex 120, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 120 (by decide)] using hk)
theorem RouteRow121Valid (j : Fin 302) :
    let route := (RouteRow121[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 121, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow121OK j
  unfold RouteRow121Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow121[j.val]?.getD default)
    (packedImage 1 RouteRow121Reversals j.val == 1)
    (blockIndex 121, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 121 (by decide)] using hk)
theorem RouteRow122Valid (j : Fin 302) :
    let route := (RouteRow122[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 122, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow122OK j
  unfold RouteRow122Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow122[j.val]?.getD default)
    (packedImage 1 RouteRow122Reversals j.val == 1)
    (blockIndex 122, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 122 (by decide)] using hk)
theorem RouteRow124Valid (j : Fin 302) :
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
theorem RouteRow125Valid (j : Fin 302) :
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
theorem RouteRow128Valid (j : Fin 302) :
    let route := (RouteRow128[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 128, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow128OK j
  unfold RouteRow128Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow128[j.val]?.getD default)
    (packedImage 1 RouteRow128Reversals j.val == 1)
    (blockIndex 128, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 128 (by decide)] using hk)
theorem RouteRow129Valid (j : Fin 302) :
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
theorem RouteRow130Valid (j : Fin 302) :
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
theorem RouteRow131Valid (j : Fin 302) :
    let route := (RouteRow131[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 131, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow131OK j
  unfold RouteRow131Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow131[j.val]?.getD default)
    (packedImage 1 RouteRow131Reversals j.val == 1)
    (blockIndex 131, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 131 (by decide)] using hk)
theorem RouteRow133Valid (j : Fin 302) :
    let route := (RouteRow133[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 133, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow133OK j
  unfold RouteRow133Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow133[j.val]?.getD default)
    (packedImage 1 RouteRow133Reversals j.val == 1)
    (blockIndex 133, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 133 (by decide)] using hk)
theorem RouteRow134Valid (j : Fin 302) :
    let route := (RouteRow134[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 134, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow134OK j
  unfold RouteRow134Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow134[j.val]?.getD default)
    (packedImage 1 RouteRow134Reversals j.val == 1)
    (blockIndex 134, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 134 (by decide)] using hk)
theorem RouteRow136Valid (j : Fin 302) :
    let route := (RouteRow136[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 136, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow136OK j
  unfold RouteRow136Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow136[j.val]?.getD default)
    (packedImage 1 RouteRow136Reversals j.val == 1)
    (blockIndex 136, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 136 (by decide)] using hk)
theorem RouteRow137Valid (j : Fin 302) :
    let route := (RouteRow137[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 137, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow137OK j
  unfold RouteRow137Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow137[j.val]?.getD default)
    (packedImage 1 RouteRow137Reversals j.val == 1)
    (blockIndex 137, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 137 (by decide)] using hk)
theorem RouteRow138Valid (j : Fin 302) :
    let route := (RouteRow138[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 138, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow138OK j
  unfold RouteRow138Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow138[j.val]?.getD default)
    (packedImage 1 RouteRow138Reversals j.val == 1)
    (blockIndex 138, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 138 (by decide)] using hk)
theorem RouteRow139Valid (j : Fin 302) :
    let route := (RouteRow139[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 139, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow139OK j
  unfold RouteRow139Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow139[j.val]?.getD default)
    (packedImage 1 RouteRow139Reversals j.val == 1)
    (blockIndex 139, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 139 (by decide)] using hk)
theorem RouteRow140Valid (j : Fin 302) :
    let route := (RouteRow140[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 140, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow140OK j
  unfold RouteRow140Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow140[j.val]?.getD default)
    (packedImage 1 RouteRow140Reversals j.val == 1)
    (blockIndex 140, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 140 (by decide)] using hk)
theorem RouteRow142Valid (j : Fin 302) :
    let route := (RouteRow142[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 142, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow142OK j
  unfold RouteRow142Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow142[j.val]?.getD default)
    (packedImage 1 RouteRow142Reversals j.val == 1)
    (blockIndex 142, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 142 (by decide)] using hk)
theorem RouteRow143Valid (j : Fin 302) :
    let route := (RouteRow143[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 143, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow143OK j
  unfold RouteRow143Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow143[j.val]?.getD default)
    (packedImage 1 RouteRow143Reversals j.val == 1)
    (blockIndex 143, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 143 (by decide)] using hk)
theorem RouteRow145Valid (j : Fin 302) :
    let route := (RouteRow145[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 145, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow145OK j
  unfold RouteRow145Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow145[j.val]?.getD default)
    (packedImage 1 RouteRow145Reversals j.val == 1)
    (blockIndex 145, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 145 (by decide)] using hk)
theorem RouteRow146Valid (j : Fin 302) :
    let route := (RouteRow146[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 146, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow146OK j
  unfold RouteRow146Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow146[j.val]?.getD default)
    (packedImage 1 RouteRow146Reversals j.val == 1)
    (blockIndex 146, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 146 (by decide)] using hk)
theorem RouteRow147Valid (j : Fin 302) :
    let route := (RouteRow147[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 147, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow147OK j
  unfold RouteRow147Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow147[j.val]?.getD default)
    (packedImage 1 RouteRow147Reversals j.val == 1)
    (blockIndex 147, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 147 (by decide)] using hk)
theorem RouteRow148Valid (j : Fin 302) :
    let route := (RouteRow148[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 148, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow148OK j
  unfold RouteRow148Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow148[j.val]?.getD default)
    (packedImage 1 RouteRow148Reversals j.val == 1)
    (blockIndex 148, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 148 (by decide)] using hk)
theorem RouteRow149Valid (j : Fin 302) :
    let route := (RouteRow149[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 149, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow149OK j
  unfold RouteRow149Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow149[j.val]?.getD default)
    (packedImage 1 RouteRow149Reversals j.val == 1)
    (blockIndex 149, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 149 (by decide)] using hk)
theorem RouteRow150Valid (j : Fin 302) :
    let route := (RouteRow150[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 150, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow150OK j
  unfold RouteRow150Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow150[j.val]?.getD default)
    (packedImage 1 RouteRow150Reversals j.val == 1)
    (blockIndex 150, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 150 (by decide)] using hk)
theorem RouteRow281Valid (j : Fin 302) :
    let route := (RouteRow281[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 281, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow281OK j
  unfold RouteRow281Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow281[j.val]?.getD default)
    (packedImage 1 RouteRow281Reversals j.val == 1)
    (blockIndex 281, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 281 (by decide)] using hk)
theorem RouteRow285Valid (j : Fin 302) :
    let route := (RouteRow285[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 285, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow285OK j
  unfold RouteRow285Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow285[j.val]?.getD default)
    (packedImage 1 RouteRow285Reversals j.val == 1)
    (blockIndex 285, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 285 (by decide)] using hk)
theorem RouteRow286Valid (j : Fin 302) :
    let route := (RouteRow286[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 286, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow286OK j
  unfold RouteRow286Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow286[j.val]?.getD default)
    (packedImage 1 RouteRow286Reversals j.val == 1)
    (blockIndex 286, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 286 (by decide)] using hk)
theorem RouteRow291Valid (j : Fin 302) :
    let route := (RouteRow291[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 291, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow291OK j
  unfold RouteRow291Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow291[j.val]?.getD default)
    (packedImage 1 RouteRow291Reversals j.val == 1)
    (blockIndex 291, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 291 (by decide)] using hk)
theorem RouteRow295Valid (j : Fin 302) :
    let route := (RouteRow295[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 295, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow295OK j
  unfold RouteRow295Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow295[j.val]?.getD default)
    (packedImage 1 RouteRow295Reversals j.val == 1)
    (blockIndex 295, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 295 (by decide)] using hk)
theorem RouteRow296Valid (j : Fin 302) :
    let route := (RouteRow296[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 296, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow296OK j
  unfold RouteRow296Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow296[j.val]?.getD default)
    (packedImage 1 RouteRow296Reversals j.val == 1)
    (blockIndex 296, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 296 (by decide)] using hk)
theorem RouteRow297Valid (j : Fin 302) :
    let route := (RouteRow297[j.val]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 297, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow297OK j
  unfold RouteRow297Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow297[j.val]?.getD default)
    (packedImage 1 RouteRow297Reversals j.val == 1)
    (blockIndex 297, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 297 (by decide)] using hk)

/-- The base positions and action digits for all row routes. -/
def firstRoutes : Array (Fin 67 × List (Fin 2)) := #[(0, []), (0, [1, 0]), (0, [0]), (0, [0, 0
    ]), (1, []), (1, [0]), (2, []), (3, []), (2, [1, 0]), (3, [1, 0]), (2, [0]), (3, [0]), (2, [
    0, 0]), (3, [0, 0]), (4, []), (5, []), (6, []), (5, [0]), (6, [0]), (7, []), (8, []), (9, [
    ]), (10, []), (9, [1]), (10, [1]), (11, []), (12, []), (13, []), (14, []), (15, []), (16, [
    ]), (17, []), (18, []), (19, []), (19, [1]), (20, []), (21, []), (22, []), (23, []), (24, [
    ]), (9, [1, 0]), (10, [1, 0]), (7, [1, 0]), (8, [1, 0]), (11, [1, 0]), (12, [1, 0]), (9, [0,
    0, 0]), (10, [0, 0, 0]), (16, [1, 0]), (17, [1, 0]), (13, [1, 0]), (14, [1, 0]), (15, [1, 0
    ]), (19, [1, 0]), (18, [1, 0]), (20, [1, 0]), (19, [0, 0, 0]), (21, [1, 0]), (24, [1, 0]),
    (22, [1, 0]), (23, [1, 0]), (25, []), (25, [1, 0]), (26, []), (26, [1, 0]), (27, []), (28, [
    ]), (27, [1, 0]), (28, [1, 0]), (29, []), (29, [1, 0]), (30, []), (30, [1, 0]), (31, []),
    (32, []), (33, []), (32, [1, 0]), (33, [1, 0]), (9, [0]), (10, [0]), (11, [0]), (12, [0]),
    (7, [0]), (8, [0]), (9, [0, 1]), (10, [0, 1]), (16, [0]), (17, [0]), (13, [0]), (14, [0]),
    (15, [0]), (19, [0]), (20, [0]), (18, [0]), (19, [0, 1]), (21, [0]), (24, [0]), (22, [0]),
    (23, [0]), (25, [1]), (26, [1]), (25, [0]), (26, [0]), (27, [1]), (28, [1]), (27, [0]), (28,
    [0]), (29, [1]), (30, [1]), (29, [0]), (30, [0]), (31, [0]), (32, [1]), (33, [1]), (32, [0
    ]), (33, [0]), (34, []), (35, []), (35, [1]), (34, [0, 0]), (36, []), (37, []), (38, []),
    (38, [1]), (39, []), (40, []), (40, [1]), (39, [0, 0]), (41, []), (42, []), (43, []), (44, [
    ]), (44, [1]), (45, []), (46, []), (46, [1]), (47, []), (48, []), (49, []), (50, []), (51, [
    ]), (51, [1]), (52, []), (53, []), (53, [1]), (54, []), (55, []), (56, []), (57, []), (58, [
    ]), (59, []), (59, [1]), (11, [0, 0]), (12, [0, 0]), (9, [1, 0, 0]), (10, [1, 0, 0]), (9, [
    0, 0]), (10, [0, 0]), (7, [0, 0]), (8, [0, 0]), (13, [0, 0]), (14, [0, 0]), (16, [0, 0]),
    (17, [0, 0]), (15, [0, 0]), (20, [0, 0]), (19, [1, 0, 0]), (19, [0, 0]), (18, [0, 0]), (21,
    [0, 0]), (22, [0, 0]), (24, [0, 0]), (23, [0, 0]), (35, [0]), (34, [1, 0]), (34, [0]), (35,
    [0, 1]), (37, [0]), (38, [0]), (36, [0]), (38, [0, 1]), (40, [0]), (39, [1, 0]), (39, [0]),
    (40, [0, 1]), (41, [0]), (43, [0]), (44, [0]), (42, [0]), (44, [0, 1]), (26, [0, 0, 0]),
    (25, [0, 0, 0]), (26, [1, 0, 0]), (25, [1, 0, 0]), (27, [1, 0, 0]), (27, [0, 0, 0]), (28, [
    0, 0, 0]), (28, [1, 0, 0]), (30, [0, 0, 0]), (29, [0, 0, 0]), (30, [1, 0, 0]), (29, [1, 0, 0
    ]), (31, [0, 0, 0]), (32, [1, 0, 0]), (32, [0, 0, 0]), (33, [0, 0, 0]), (33, [1, 0, 0]),
    (46, [1, 0]), (45, [1, 0]), (47, [1, 0]), (46, [0, 0, 0]), (50, [1, 0]), (51, [1, 0]), (48,
    [1, 0]), (49, [1, 0]), (51, [0, 0, 0]), (53, [1, 0]), (52, [1, 0]), (54, [1, 0]), (53, [0,
    0, 0]), (55, [1, 0]), (58, [1, 0]), (59, [1, 0]), (56, [1, 0]), (57, [1, 0]), (59, [0, 0, 0
    ]), (26, [0, 1]), (26, [0, 0]), (25, [0, 1]), (25, [0, 0]), (27, [0, 0]), (27, [0, 1]), (28,
    [0, 1]), (28, [0, 0]), (30, [0, 1]), (30, [0, 0]), (29, [0, 1]), (29, [0, 0]), (31, [0, 0]),
    (32, [0, 0]), (32, [0, 1]), (33, [0, 1]), (33, [0, 0]), (46, [0]), (47, [0]), (45, [0]),
    (46, [0, 1]), (50, [0]), (51, [0]), (48, [0]), (49, [0]), (51, [0, 1]), (53, [0]), (54, [0
    ]), (52, [0]), (53, [0, 1]), (55, [0]), (58, [0]), (59, [0]), (56, [0]), (57, [0]), (59, [0,
    1]), (47, [0, 0]), (46, [1, 0, 0]), (46, [0, 0]), (45, [0, 0]), (48, [0, 0]), (50, [0, 0]),
    (51, [1, 0, 0]), (51, [0, 0]), (49, [0, 0]), (54, [0, 0]), (53, [1, 0, 0]), (53, [0, 0]),
    (52, [0, 0]), (55, [0, 0]), (56, [0, 0]), (58, [0, 0]), (59, [1, 0, 0]), (59, [0, 0]), (57,
    [0, 0]), (60, []), (60, [1, 0]), (60, [0]), (60, [0, 0]), (61, []), (62, []), (61, [0]),
    (62, [1, 0]), (62, [0]), (62, [0, 0]), (63, []), (63, [1, 0]), (63, [0]), (63, [0, 0]), (64,
    []), (65, []), (66, []), (65, [0]), (66, [1, 0]), (66, [0]), (66, [0, 0])]

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 302) : Fin 67 × List (Fin 2) :=
  firstRoutes[i.val]!

local notation "baseIndex" => Fin.ofNat _

/-- The base flag positions from which row routes begin. -/
def bases : Fin 67 → Fin 302 := ![baseIndex 0, baseIndex 4, baseIndex 6, baseIndex 7,
    baseIndex 14, baseIndex 15, baseIndex 16, baseIndex 19, baseIndex 20, baseIndex 21,
    baseIndex 22, baseIndex 25, baseIndex 26, baseIndex 27, baseIndex 28, baseIndex 29,
    baseIndex 30, baseIndex 31, baseIndex 32, baseIndex 33, baseIndex 35, baseIndex 36,
    baseIndex 37, baseIndex 38, baseIndex 39, baseIndex 61, baseIndex 63, baseIndex 65,
    baseIndex 66, baseIndex 69, baseIndex 71, baseIndex 73, baseIndex 74, baseIndex 75,
    baseIndex 116, baseIndex 117, baseIndex 120, baseIndex 121, baseIndex 122, baseIndex
    124, baseIndex 125, baseIndex 128, baseIndex 129, baseIndex 130, baseIndex 131,
    baseIndex 133, baseIndex 134, baseIndex 136, baseIndex 137, baseIndex 138, baseIndex
    139, baseIndex 140, baseIndex 142, baseIndex 143, baseIndex 145, baseIndex 146,
    baseIndex 147, baseIndex 148, baseIndex 149, baseIndex 150, baseIndex 281, baseIndex
    285, baseIndex 286, baseIndex 291, baseIndex 295, baseIndex 296, baseIndex 297]

/-- The validity condition for the first step of the route at this flag. -/
abbrev firstOK (i : Fin 302) : Prop :=
  (sizedRun flagsSize actions (firstRoute i).2 i i).1.val = (bases (firstRoute i).1).val

theorem firstPart0 : ∀ i : Fin (indexSliceWidth 302 (0 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (0 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart1 : ∀ i : Fin (indexSliceWidth 302 (1 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (1 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart2 : ∀ i : Fin (indexSliceWidth 302 (2 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (2 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart3 : ∀ i : Fin (indexSliceWidth 302 (3 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (3 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart4 : ∀ i : Fin (indexSliceWidth 302 (4 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (4 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart5 : ∀ i : Fin (indexSliceWidth 302 (5 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (5 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart6 : ∀ i : Fin (indexSliceWidth 302 (6 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (6 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart7 : ∀ i : Fin (indexSliceWidth 302 (7 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (7 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart8 : ∀ i : Fin (indexSliceWidth 302 (8 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (8 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart9 : ∀ i : Fin (indexSliceWidth 302 (9 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (9 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart10 : ∀ i : Fin (indexSliceWidth 302 (10 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (10 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart11 : ∀ i : Fin (indexSliceWidth 302 (11 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (11 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart12 : ∀ i : Fin (indexSliceWidth 302 (12 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (12 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart13 : ∀ i : Fin (indexSliceWidth 302 (13 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (13 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart14 : ∀ i : Fin (indexSliceWidth 302 (14 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (14 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart15 : ∀ i : Fin (indexSliceWidth 302 (15 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (15 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart16 : ∀ i : Fin (indexSliceWidth 302 (16 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (16 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart17 : ∀ i : Fin (indexSliceWidth 302 (17 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (17 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart18 : ∀ i : Fin (indexSliceWidth 302 (18 : Fin ((302 + 15) / 16))),
    firstOK (indexFromSlice (18 : Fin ((302 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel

theorem firstAll : ∀ i : Fin 302, firstOK i := by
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
  · exact firstPart17
  · exact firstPart18

/-- The cell routes for the selected base flag positions. -/
def routeRows : Fin 67 → Array (Route 2) := ![RouteRow000, RouteRow004, RouteRow006,
    RouteRow007, RouteRow014, RouteRow015, RouteRow016, RouteRow019, RouteRow020, RouteRow021,
    RouteRow022, RouteRow025, RouteRow026, RouteRow027, RouteRow028, RouteRow029, RouteRow030,
    RouteRow031, RouteRow032, RouteRow033, RouteRow035, RouteRow036, RouteRow037, RouteRow038,
    RouteRow039, RouteRow061, RouteRow063, RouteRow065, RouteRow066, RouteRow069, RouteRow071,
    RouteRow073, RouteRow074, RouteRow075, RouteRow116, RouteRow117, RouteRow120, RouteRow121,
    RouteRow122, RouteRow124, RouteRow125, RouteRow128, RouteRow129, RouteRow130, RouteRow131,
    RouteRow133, RouteRow134, RouteRow136, RouteRow137, RouteRow138, RouteRow139, RouteRow140,
    RouteRow142, RouteRow143, RouteRow145, RouteRow146, RouteRow147, RouteRow148, RouteRow149,
    RouteRow150, RouteRow281, RouteRow285, RouteRow286, RouteRow291, RouteRow295, RouteRow296,
    RouteRow297]

/-- The output serialization keys for a flag-pair cell on a base row. -/
def rowKeys (a : Fin 67) (j : Fin 302) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative
    ((routeRows a)[j.val]?.getD default)).keys

private theorem rowAt (a : Fin 67) (j : Fin 302)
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

theorem rowKeys_eq (a : Fin 67) (j : Fin 302) :
    gluingEither (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm)
      (rowKeys a j) := by
  fin_cases a
  · exact rowAt _ _ 0 _ (RouteRow000Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 4 _ (RouteRow004Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 6 _ (RouteRow006Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 7 _ (RouteRow007Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 14 _ (RouteRow014Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 15 _ (RouteRow015Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 16 _ (RouteRow016Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 19 _ (RouteRow019Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 20 _ (RouteRow020Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 21 _ (RouteRow021Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 22 _ (RouteRow022Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 25 _ (RouteRow025Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 26 _ (RouteRow026Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 27 _ (RouteRow027Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 28 _ (RouteRow028Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 29 _ (RouteRow029Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 30 _ (RouteRow030Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 31 _ (RouteRow031Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 32 _ (RouteRow032Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 33 _ (RouteRow033Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 35 _ (RouteRow035Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 36 _ (RouteRow036Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 37 _ (RouteRow037Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 38 _ (RouteRow038Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 39 _ (RouteRow039Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 61 _ (RouteRow061Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 63 _ (RouteRow063Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 65 _ (RouteRow065Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 66 _ (RouteRow066Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 69 _ (RouteRow069Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 71 _ (RouteRow071Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 73 _ (RouteRow073Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 74 _ (RouteRow074Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 75 _ (RouteRow075Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 116 _ (RouteRow116Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 117 _ (RouteRow117Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 120 _ (RouteRow120Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 121 _ (RouteRow121Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 122 _ (RouteRow122Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 124 _ (RouteRow124Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 125 _ (RouteRow125Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 128 _ (RouteRow128Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 129 _ (RouteRow129Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 130 _ (RouteRow130Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 131 _ (RouteRow131Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 133 _ (RouteRow133Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 134 _ (RouteRow134Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 136 _ (RouteRow136Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 137 _ (RouteRow137Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 138 _ (RouteRow138Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 139 _ (RouteRow139Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 140 _ (RouteRow140Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 142 _ (RouteRow142Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 143 _ (RouteRow143Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 145 _ (RouteRow145Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 146 _ (RouteRow146Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 147 _ (RouteRow147Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 148 _ (RouteRow148Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 149 _ (RouteRow149Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 150 _ (RouteRow150Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 281 _ (RouteRow281Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 285 _ (RouteRow285Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 286 _ (RouteRow286Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 291 _ (RouteRow291Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 295 _ (RouteRow295Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 296 _ (RouteRow296Valid j) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 297 _ (RouteRow297Valid j) (by checked_rfl) (by checked_rfl)

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 302) : List PatternKey :=
  rowKeys (firstRoute i).1 (sizedRun flagsSize actions (firstRoute i).2 j j).2

theorem keys_eq (i j : Fin 302) (_h : i ≤ j) :
    gluingEither (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm)
      (keys i j) :=
  gluingEither_of_sized_row flagsSize actions (firstRoute i).2 i (bases (firstRoute i).1)
    (Fin.ext (firstAll i)) (rowKeys (firstRoute i).1) (rowKeys_eq (firstRoute i).1) j

end EN.Certificate.ReplayFlagActions.Block342
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block342 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block342

open EN.Certificate.ReplayGluingRows.Block342 (flagsSize)



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block342.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block342.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block342.keys (i.cast flagsSize)
    (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block342.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) := by
  have checked := EN.Certificate.ReplayFlagActions.Block342.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- Read the checked rational entry at indices of the block's flag list. -/
noncomputable def matrixAtFlags (i j : Fin block.flags.size) : ℚ :=
  EN.Certificate.ReplaySquareRows.Block342.matrixQ (i.cast flagsSize) (j.cast flagsSize)

theorem matrixAtFlags_eq (i j : Fin block.flags.size) :
    matrixAtFlags i j = replaySquareCoefficient block i.val j.val :=
  VerifiedFlagAction.matrixAtFlags_eq_of_size flagsSize
    EN.Certificate.ReplaySquareRows.Block342.matrixQ
    (replaySquareCoefficient block) EN.Certificate.ReplaySquareRows.Block342.matrixQ_eq i j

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
    replayBlockTerms ReplaySquareRows.Block342.matrixQ
      (reflectUpperKeys ReplayFlagActions.Block342.keys) :=
  VerifiedFlagAction.replayBlockTerms_cast flagsSize
    ReplaySquareRows.Block342.matrixQ
    ReplayFlagActions.Block342.keys

theorem termSlice_numeric (start count : ℕ) (h : start + count ≤ 302) :
    termSlice start count (flagsSize.symm ▸ h) =
      replayBlockTermsSlice ReplaySquareRows.Block342.matrixQ (reflectUpperKeys
        ReplayFlagActions.Block342.keys) start count h :=
  VerifiedFlagAction.replayBlockTermsSlice_cast flagsSize
    ReplaySquareRows.Block342.matrixQ
    ReplayFlagActions.Block342.keys start count h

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


end EN.Certificate.ReplayVerifiedBlock.Block342
end
end
end
