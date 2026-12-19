/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock300.B0000
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block300.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericPackedRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherGluing
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitPairRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block300Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock

/-! Check gluing witnesses and assemble the verified table for block 300. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block300.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block300.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block300



open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction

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
    Representatives1664.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block300
end
end

/- EN.Certificate.ReplayFlagActions.Block300.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block300



open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction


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

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160, page0192, page0224, page0256,
    page0288, page0320, page0352, page0384, page0416, page0448, page0480, page0512, page0544,
    page0576, page0608, page0640, page0672, page0704, page0736, page0768, page0800, page0832,
    page0864, page0896, page0928, page0960, page0992, page1024, page1056, page1088, page1120,
    page1152, page1184, page1216, page1248, page1280, page1312, page1344, page1376, page1408,
    page1440, page1472, page1504, page1536, page1568, page1600, page1632, page1664]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := by
  checked_rfl


theorem numericPages_eq : numericPages = representativePages.map (fun page => page.coordinates)
    := by
  simp only [numericPages, representativePages, List.map_toArray, List.map_cons, List.map_nil]
  rfl

end EN.Certificate.ReplayFlagActions.Block300
end
end
end

/- EN.Certificate.ReplayFlagActions.Block300.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block300.PackedCoordinates -/
section
namespace EN.Certificate.ReplayFlagActions.Block300



open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "105303454660043213259145559738097517493186024017449679968948304543910\
    6728827519675390812095346642657697940162125037191723303989148935965765714938241334198099\
    5867900572649612813185655817405135322324509419320096205606783551666338714794349371772564\
    6976113966287305280253541974546034550713222279414876423283342175803226148020636746381066\
    5842443213748179661057094729954378448028319189043133084966403040550612929379355173410349\
    5544756916648983711804308010215326854672016957582077651341968819340438173112724522342112\
    15769877131089625328973462695014639534593")
    ,
    (certificateNumeral% "106239935281764614334524921239998825835564943247619168362015811183042\
    3454255201536682287069583655931025864246292525374958291957742538753254662059056826496187\
    9179462683848234791852077463094192063905964082025564152731875522782779024149679183824213\
    5336253640449248410544545052365627042867942455311774347555882530891748712791154802403638\
    5832690011906990304394192562474570674670787465141589683746222657873874460640190039717373\
    9497051769928274073231560613415040672408843923601270221026083809113214729805625373561022\
    18820516115852198324651436937786985480448")]

theorem packedPart0 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (0 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (0 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (0 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart1 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (1 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (1 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (1 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart2 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (2 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (2 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (2 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart3 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (3 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (3 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (3 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart4 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (4 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (4 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (4 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart5 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (5 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (5 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (5 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart6 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (6 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (6 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (6 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart7 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (7 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (7 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (7 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart8 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (8 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (8 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (8 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart9 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (9 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (9 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (9 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart10 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (10 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (10 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (10 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart11 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (11 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (11 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (11 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart12 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (12 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (12 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (12 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart13 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (13 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (13 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (13 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart14 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 228 (14 : Fin ((228 + 15) / 16)))),
      packedImage 8 (packedImages g) (indexFromSlice (14 : Fin ((228 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (14 : Fin ((228 + 15) / 16)) i).val]! := by decide +kernel

theorem packedImages_eq (g : Fin 2) : ∀ i : Fin 228,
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
  · exact packedPart10 g
  · exact packedPart11 g
  · exact packedPart12 g
  · exact packedPart13 g
  · exact packedPart14 g

end EN.Certificate.ReplayFlagActions.Block300
end

/- EN.Certificate.ReplayFlagActions.Block300.Routes000 -/
section
namespace EN.Certificate.ReplayFlagActions.Block300


/-- Decode a coordinate page without stepping over each earlier page. -/
def coordinatePage (q : ℕ) : Array (ℕ × ℕ) :=
  (if q < 26 then (if q < 13 then (if q < 6 then (if q < 3 then (if q < 1 then points0000 else
    (if q < 2 then points0032 else points0064)) else (if q < 4 then points0096 else (if q < 5
    then points0128 else points0160))) else (if q < 9 then (if q < 7 then points0192 else (if q
    < 8 then points0224 else points0256)) else (if q < 11 then (if q < 10 then points0288 else
    points0320) else (if q < 12 then points0352 else points0384)))) else (if q < 19 then (if q <
    16 then (if q < 14 then points0416 else (if q < 15 then points0448 else points0480)) else
    (if q < 17 then points0512 else (if q < 18 then points0544 else points0576))) else (if q <
    22 then (if q < 20 then points0608 else (if q < 21 then points0640 else points0672)) else
    (if q < 24 then (if q < 23 then points0704 else points0736) else (if q < 25 then points0768
    else points0800))))) else (if q < 39 then (if q < 32 then (if q < 29 then (if q < 27 then
    points0832 else (if q < 28 then points0864 else points0896)) else (if q < 30 then points0928
    else (if q < 31 then points0960 else points0992))) else (if q < 35 then (if q < 33 then
    points1024 else (if q < 34 then points1056 else points1088)) else (if q < 37 then (if q < 36
    then points1120 else points1152) else (if q < 38 then points1184 else points1216)))) else
    (if q < 46 then (if q < 42 then (if q < 40 then points1248 else (if q < 41 then points1280
    else points1312)) else (if q < 44 then (if q < 43 then points1344 else points1376) else (if
    q < 45 then points1408 else points1440))) else (if q < 49 then (if q < 47 then points1472
    else (if q < 48 then points1504 else points1536)) else (if q < 51 then (if q < 50 then
    points1568 else points1600) else (if q < 52 then points1632 else points1664))))))

theorem coordinatePage_table : (List.range 53).map coordinatePage = numericPages.toList := by
  checked_rfl

/-- Look up the array of representative coordinates for a given page. -/
def coordinateLookup (q : ℕ) : Option (Array (ℕ × ℕ)) :=
  if q < 53 then some (coordinatePage q) else none

theorem coordinateLookup_eq (q : ℕ) : numericPages[q]? = coordinateLookup q := by
  have h := congrArg (fun xs => xs[q]?) coordinatePage_table
  simp only [List.getElem?_map, Array.getElem?_toList] at h
  unfold coordinateLookup
  by_cases hi : q < 53
  · rw [List.getElem?_range hi] at h
    exact h.symm.trans (by rw [ite_eq_left hi]; rfl)
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)] at h
    exact h.symm.trans (by rw [ite_eq_right hi]; rfl)

end EN.Certificate.ReplayFlagActions.Block300

section
section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;1:10;1:0;2:;3:;4:;5:;4:0010;5:0010;4\
    :10010;5:10010;6:;7:;8:;9:;10:;9:0010;10:0010;9:10010;10:10010;11:;12:;13:;13:0010;13:1001\
    0;14:;15:;16:;17:;18:;19:;20:;21:;20:1;21:1;22:;23:;24:;25:;25:1;26:;27:;28:;29:;30:;30:1;\
    31:;32:;33:;34:;35:;35:1;36:;37:;38:;16:0010;17:0010;20:01000;21:01000;18:0010;19:0010;20:\
    0010;21:0010;22:0010;23:0010;25:01000;24:0010;25:0010;26:0010;27:0010;28:0010;30:01000;29:\
    0010;30:0010;31:0010;32:0010;33:0010;35:01000;34:0010;35:0010;36:0010;37:0010;38:0010;39:;\
    40:;40:01000;41:;42:;42:01000;43:;44:;44:01000;45:;46:;47:;47:01000;48:;49:;49:01000;50:;5\
    1:;52:;52:01000;53:;54:;54:01000;55:;56:;57:;58:;58:01000;16:10010;17:10010;20:101000;21:1\
    01000;20:10010;21:10010;18:10010;19:10010;22:10010;23:10010;25:101000;25:10010;24:10010;26\
    :10010;27:10010;28:10010;30:101000;30:10010;29:10010;31:10010;32:10010;33:10010;35:101000;\
    35:10010;34:10010;36:10010;37:10010;38:10010;39:1;40:1;41:1;40:101000;42:1;42:101000;43:1;\
    44:1;45:1;44:101000;46:1;47:1;47:101000;48:1;49:1;50:1;49:101000;51:1;52:1;52:101000;53:1;\
    54:1;55:1;54:101000;56:1;57:1;58:1;58:101000;39:0010;41:0010;40:0010;40:10010;42:0010;42:1\
    0010;43:0010;45:0010;44:0010;44:10010;46:0010;47:0010;47:10010;48:0010;50:0010;49:0010;49:\
    10010;51:0010;52:0010;52:10010;53:0010;55:0010;54:0010;54:10010;56:0010;57:0010;58:0010;58\
    :10010;59:;60:;60:0010;60:10010;61:;61:0010;61:10010;62:;63:;63:0010;63:10010;64:;65:;65:0\
    010;65:10010;66:;67:;67:0010;67:10010;68:;69:;69:0010;69:10010;70:;71:;71:0010;71:10010;72\
    :;73:;74:;74:0010;74:10010"
/-- The recorded number of reversed routes for row 000. -/
def RouteRow000Reversals : ℕ := 12

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 228) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow000Reversals j.val == 1)
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 228, RouteRow000Check j :=
  Scan000325.checkRow (w := 228) RouteRow000 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow000Reversals j == 1)
    (0, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 2) := doubleRoutes% "75:;76:;77:;78:;77:10;78:0010;77:0;78:1001\
    0;79:;80:;81:;82:;83:;82:0010;83:0010;82:10010;83:10010;84:;85:;86:;86:0010;86:10010;87:;8\
    8:;89:;90:;91:;92:;93:;94:;93:1;94:1;95:;96:;97:;98:;98:1;99:;100:;101:;102:;103:;103:1;10\
    4:;105:;106:;107:;108:;108:1;109:;110:;111:;89:0010;90:0010;93:01000;94:01000;91:0010;92:0\
    010;93:0010;94:0010;95:0010;96:0010;98:01000;97:0010;98:0010;99:0010;100:0010;101:0010;103\
    :01000;102:0010;103:0010;104:0010;105:0010;106:0010;108:01000;107:0010;108:0010;109:0010;1\
    10:0010;111:0010;112:;113:;113:01000;114:;115:;115:01000;116:;117:;117:01000;118:;119:;120\
    :;120:01000;121:;122:;122:01000;123:;124:;125:;125:01000;126:;127:;127:01000;128:;129:;130\
    :;131:;131:01000;89:10010;90:10010;93:101000;94:101000;93:10010;94:10010;91:10010;92:10010\
    \x3b95:10010;96:10010;98:101000;98:10010;97:10010;99:10010;100:10010;101:10010;103:101000;\
    103:10010;102:10010;104:10010;105:10010;106:10010;108:101000;108:10010;107:10010;109:10010\
    \x3b110:10010;111:10010;112:1;113:1;114:1;113:101000;115:1;115:101000;116:1;117:1;118:1;11\
    7:101000;119:1;120:1;120:101000;121:1;122:1;123:1;122:101000;124:1;125:1;125:101000;126:1;\
    127:1;128:1;127:101000;129:1;130:1;131:1;131:101000;112:0010;114:0010;113:0010;113:10010;1\
    15:0010;115:10010;116:0010;118:0010;117:0010;117:10010;119:0010;120:0010;120:10010;121:001\
    0;123:0010;122:0010;122:10010;124:0010;125:0010;125:10010;126:0010;128:0010;127:0010;127:1\
    0010;129:0010;130:0010;131:0010;131:10010;132:;133:;133:0010;133:10010;134:;134:0010;134:1\
    0010;135:;136:;136:0010;136:10010;137:;138:;138:0010;138:10010;139:;140:;140:0010;140:1001\
    0;141:;142:;142:0010;142:10010;143:;144:;144:0010;144:10010;145:;146:;147:;147:0010;147:10\
    010"
/-- The recorded number of reversed routes for row 004. -/
def RouteRow004Reversals : ℕ := 80

/-- The route validity condition for a column of row 004. -/
abbrev RouteRow004Check (j : Fin 224) : Prop :=
  let route := (RouteRow004[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow004Reversals j.val == 1)
    (4, 4 + j.val) = true

theorem RouteRow004OK : ∀ j : Fin 224, RouteRow004Check j :=
  Scan000325.checkRow (w := 224) RouteRow004 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow004Reversals j == 1)
    (4, 4 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 005. -/
def RouteRow005 : Array (Route 2) := doubleRoutes% "148:;78:00100;149:;78:10;149:10;78:0;149:0\
    \x3b150:;151:;152:;153:;154:;153:0010;154:0010;153:10010;154:10010;155:;156:;157:;157:0010\
    \x3b157:10010;158:;159:;160:;161:;162:;163:;164:;165:;164:1;165:1;166:;167:;168:;169:;169:\
    1;170:;171:;172:;173:;174:;174:1;175:;176:;177:;178:;179:;179:1;180:;181:;182:;160:0010;16\
    1:0010;164:01000;165:01000;162:0010;163:0010;164:0010;165:0010;166:0010;167:0010;169:01000\
    \x3b168:0010;169:0010;170:0010;171:0010;172:0010;174:01000;173:0010;174:0010;175:0010;176:\
    0010;177:0010;179:01000;178:0010;179:0010;180:0010;181:0010;182:0010;183:;184:;184:01000;1\
    85:;186:;186:01000;187:;188:;188:01000;189:;190:;191:;191:01000;192:;193:;193:01000;194:;1\
    95:;196:;196:01000;197:;198:;198:01000;199:;200:;201:;202:;202:01000;160:10010;161:10010;1\
    64:101000;165:101000;164:10010;165:10010;162:10010;163:10010;166:10010;167:10010;169:10100\
    0;169:10010;168:10010;170:10010;171:10010;172:10010;174:101000;174:10010;173:10010;175:100\
    10;176:10010;177:10010;179:101000;179:10010;178:10010;180:10010;181:10010;182:10010;183:1;\
    184:1;185:1;184:101000;186:1;186:101000;187:1;188:1;189:1;188:101000;190:1;191:1;191:10100\
    0;192:1;193:1;194:1;193:101000;195:1;196:1;196:101000;197:1;198:1;199:1;198:101000;200:1;2\
    01:1;202:1;202:101000;183:0010;185:0010;184:0010;184:10010;186:0010;186:10010;187:0010;189\
    :0010;188:0010;188:10010;190:0010;191:0010;191:10010;192:0010;194:0010;193:0010;193:10010;\
    195:0010;196:0010;196:10010;197:0010;199:0010;198:0010;198:10010;200:0010;201:0010;202:001\
    0;202:10010;203:;204:;204:0010;204:10010;205:;205:0010;205:10010;206:;207:;207:0010;207:10\
    010;208:;209:;209:0010;209:10010;210:;211:;211:0010;211:10010;212:;213:;213:0010;213:10010\
    \x3b214:;215:;215:0010;215:10010;216:;217:;218:;218:0010;218:10010"
/-- The recorded number of reversed routes for row 005. -/
def RouteRow005Reversals : ℕ := 122

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 223) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow005Reversals j.val == 1)
    (5, 5 + j.val) = true

theorem RouteRow005OK : ∀ j : Fin 223, RouteRow005Check j :=
  Scan000325.checkRow (w := 223) RouteRow005 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow005Reversals j == 1)
    (5, 5 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "219:;220:;221:;222:;223:;222:0010;223:0010;222\
    :10010;223:10010;224:;225:;226:;226:0010;226:10010;227:;228:;222:00100;223:00100;220:000;221:0\
    00;222:000;223:000;222:010;223:010;224:000;226:00100;225:000;226:000;226:010;227:000;228:000;2\
    29:;229:00100;230:;230:1;231:;231:00100;232:;232:00100;233:;233:1;234:;235:;235:00100;222:10;2\
    23:10;222:0100;223:0100;220:00;221:00;222:00;223:00;224:00;226:10;226:0100;225:00;226:00;227:0\
    0;228:00;229:0010;230:10;229:10;230:101;231:0010;231:10;232:0010;233:10;232:10;233:101;234:10;\
    235:0010;235:10;230:1010;229:000;229:0100;230:000;231:000;231:0100;233:1010;232:000;232:0100;2\
    33:000;234:000;235:000;235:0100;236:;236:1010;236:10;237:;238:;238:1010;238:10;239:;239:1010;2\
    39:10;240:;241:;242:;242:1010;242:10;222:0;223:0;222:10100;223:10100;222:100;223:100;220:0;221\
    :0;224:0;226:0;226:10100;226:100;225:0;227:0;228:0;229:10010;230:0;230:01;229:0;231:10010;231:\
    0;232:10010;233:0;233:01;232:0;234:0;235:10010;235:0;230:010;229:010;230:1000;229:10100;231:01\
    0;231:10100;233:010;232:010;233:1000;232:10100;234:010;235:010;235:10100;236:1;236:010;237:0;2\
    36:0;238:1;238:010;238:0;239:1;239:010;240:0;239:0;241:0;242:1;242:010;242:0;230:00;230:001;22\
    9:00;229:100;231:00;231:100;233:00;233:001;232:00;232:100;234:00;235:00;235:100;236:0010;237:0\
    0;236:00;236:01;238:0010;238:00;238:01;239:0010;240:00;239:00;239:01;241:00;242:0010;242:00;24\
    2:01;237:000;236:000;236:001;236:1001;238:000;238:001;238:1001;240:000;239:000;239:001;239:100\
    1;241:000;242:000;242:001;242:1001;243:;243:000;243:00;243:0;244:;244:000;244:00;244:0;245:;24\
    5:000;245:00;245:0;246:;247:;247:000;247:00;247:0"
/-- The recorded number of reversed routes for row 012. -/
def RouteRow012Reversals : ℕ := 0

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 216) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow012Reversals j.val == 1)
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 216, RouteRow012Check j :=
  Scan000325.checkRow (w := 216) RouteRow012 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow012Reversals j == 1)
    (12, 12 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction

/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "248:;249:;250:;251:;250:0010;251:0010;250:1001\
    0;251:10010;252:;253:;254:;254:0010;254:10010;255:;256:;257:;258:;259:;260:;261:;262:;261:1;26\
    2:1;263:;264:;265:;266:;266:1;267:;268:;269:;270:;271:;271:1;272:;273:;274:;275:;276:;276:1;27\
    7:;278:;279:;257:0010;258:0010;261:01000;262:01000;259:10;260:0010;261:0010;262:0010;263:0010;\
    264:0010;266:01000;265:0010;266:0010;267:0010;268:0010;269:0010;271:01000;270:0010;271:0010;27\
    2:0010;273:0010;274:0010;276:01000;275:0010;276:0010;277:0010;278:0010;279:0010;280:;281:;281:\
    01000;282:;283:;283:01000;284:;285:;285:01000;286:;287:;288:;288:01000;289:;290:;290:01000;291\
    :;292:;293:;293:01000;294:;295:;295:01000;296:;297:;298:;299:;299:01000;257:10010;258:10010;26\
    1:101000;262:101000;261:10010;262:10010;259:0;260:10010;263:10010;264:10010;266:101000;266:100\
    10;265:10010;267:10010;268:10010;269:10010;271:101000;271:10010;270:10010;272:10010;273:10010;\
    274:10010;276:101000;276:10010;275:10010;277:10010;278:10010;279:10010;280:1;281:1;282:1;281:1\
    01000;283:1;283:101000;284:1;285:1;286:1;285:101000;287:1;288:1;288:101000;289:1;290:1;291:1;2\
    90:101000;292:1;293:1;293:101000;294:1;295:1;296:1;295:101000;297:1;298:1;299:1;299:101000;280\
    :0010;282:0010;281:0010;281:10010;283:0010;283:10010;284:0010;286:0010;285:0010;285:10010;287:\
    0010;288:0010;288:10010;289:0010;291:0010;290:0010;290:10010;292:0010;293:0010;293:10010;294:0\
    010;296:0010;295:0010;295:10010;297:0010;298:0010;299:0010;299:10010;300:;301:;301:0010;301:10\
    010;302:;302:0010;302:10010;303:;304:;304:0010;304:10010;305:;306:;306:0010;306:10010;307:;308\
    :;308:0010;308:10010;309:;310:;310:0010;310:10010;311:;312:;312:0010;312:10010;313:;314:;315:;\
    315:0010;315:10010"
/-- The recorded number of reversed routes for row 013. -/
def RouteRow013Reversals : ℕ := 40564819207303340988631990927360

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 215) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow013Reversals j.val == 1)
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 215, RouteRow013Check j :=
  Scan000325.checkRow (w := 215) RouteRow013 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow013Reversals j == 1)
    (13, 13 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 2) := doubleRoutes% "316:;317:;318:;317:0010;318:0010;317:10010;318\
    :10010;319:;320:;321:;321:0010;321:10010;322:;323:;324:;325:;260:00100;326:;327:;328:;327:1;32\
    8:1;329:;330:;331:;332:;332:1;333:;334:;335:;336:;337:;337:1;338:;339:;340:;341:;342:;342:1;34\
    3:;344:;345:;324:0010;325:0010;327:01000;328:01000;260:10;326:10;327:0010;328:0010;329:0010;33\
    0:0010;332:01000;331:0010;332:0010;333:0010;334:0010;335:0010;337:01000;336:0010;337:0010;338:\
    0010;339:0010;340:0010;342:01000;341:0010;342:0010;343:0010;344:0010;345:0010;346:;347:;347:01\
    000;348:;349:;349:01000;350:;351:;351:01000;352:;353:;354:;354:01000;355:;356:;356:01000;357:;\
    358:;359:;359:01000;360:;361:;361:01000;362:;363:;364:;365:;365:01000;324:10010;325:10010;327:\
    101000;328:101000;327:10010;328:10010;260:0;326:0;329:10010;330:10010;332:101000;332:10010;331\
    :10010;333:10010;334:10010;335:10010;337:101000;337:10010;336:10010;338:10010;339:10010;340:10\
    010;342:101000;342:10010;341:10010;343:10010;344:10010;345:10010;346:1;347:1;348:1;347:101000;\
    349:1;349:101000;350:1;351:1;352:1;351:101000;353:1;354:1;354:101000;355:1;356:1;357:1;356:101\
    000;358:1;359:1;359:101000;360:1;361:1;362:1;361:101000;363:1;364:1;365:1;365:101000;346:0010;\
    348:0010;347:0010;347:10010;349:0010;349:10010;350:0010;352:0010;351:0010;351:10010;353:0010;3\
    54:0010;354:10010;355:0010;357:0010;356:0010;356:10010;358:0010;359:0010;359:10010;360:0010;36\
    2:0010;361:0010;361:10010;363:0010;364:0010;365:0010;365:10010;366:;367:;367:0010;367:10010;36\
    8:;368:0010;368:10010;369:;370:;370:0010;370:10010;371:;372:;372:0010;372:10010;373:;374:;374:\
    0010;374:10010;375:;376:;376:0010;376:10010;377:;378:;378:0010;378:10010;379:;380:;381:;381:00\
    10;381:10010"
/-- The recorded number of reversed routes for row 014. -/
def RouteRow014Reversals : ℕ := 60847228810955011482947986456576

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 214) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow014Reversals j.val == 1)
    (14, 14 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 214, RouteRow014Check j :=
  Scan000325.checkRow (w := 214) RouteRow014 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow014Reversals j == 1)
    (14, 14 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 015. -/
def RouteRow015 : Array (Route 2) := doubleRoutes% "382:;383:;384:;385:;384:1;385:1;386:;387:;\
    388:;389:;389:1;390:;391:;392:;393:;257:00100;324:00100;394:;395:;394:1;395:1;396:;397:;39\
    8:;399:;399:1;400:;401:;402:;403:;404:;404:1;405:;406:;407:;408:;409:;409:1;410:;411:;412:\
    \x3b394:10;413:;414:;415:;261:10;327:10;416:;417:;418:;419:;420:;421:;422:;423:;424:;425:;\
    426:;427:;428:;429:;430:;431:;432:;433:;434:;435:;436:;437:;438:;439:;440:;441:;442:;443:;\
    444:;445:;446:;447:;448:;449:;450:;451:;452:;453:;454:;455:;456:;457:;458:;459:;460:;461:;\
    462:;463:;464:;465:;394:0;413:1;414:1;415:1;416:1;417:1;261:0;327:0;418:1;419:1;420:1;422:\
    1;421:1;423:1;424:1;425:1;426:1;428:1;427:1;429:1;430:1;431:1;432:1;434:1;433:1;435:1;436:\
    1;437:1;438:1;439:1;441:1;440:1;442:1;443:1;444:1;445:1;447:1;446:1;448:1;449:1;450:1;451:\
    1;452:1;454:1;453:1;455:1;456:1;457:1;458:1;459:1;461:1;460:1;462:1;463:1;464:1;465:1;466:\
    \x3b467:;468:;468:1;469:;469:1;470:;471:;472:;472:1;473:;474:;474:1;475:;476:;477:;477:1;4\
    78:;479:;479:1;480:;481:;482:;482:1;483:;484:;485:;485:1;486:;487:;488:;488:1;489:;490:;49\
    0:1;491:;492:;493:;493:1;494:;495:;496:;496:1;497:;498:;499:;499:1;500:;501:;502:;502:1;50\
    3:;504:;505:;505:1;506:;507:;508:;509:;509:1"
/-- The recorded number of reversed routes for row 015. -/
def RouteRow015Reversals : ℕ := 30582070730506034418860104450048

/-- The route validity condition for a column of row 015. -/
abbrev RouteRow015Check (j : Fin 213) : Prop :=
  let route := (RouteRow015[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow015Reversals j.val == 1)
    (15, 15 + j.val) = true

theorem RouteRow015OK : ∀ j : Fin 213, RouteRow015Check j :=
  Scan000325.checkRow (w := 213) RouteRow015 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow015Reversals j == 1)
    (15, 15 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 016. -/
def RouteRow016 : Array (Route 2) := doubleRoutes% "510:;385:01000;511:;385:101000;511:1;512:;\
    513:;514:;515:;515:1;516:;517:;393:00100;518:;258:00100;325:00100;413:1010;519:;413:010;51\
    9:1;520:;521:;522:;523:;523:1;524:;525:;526:;527:;528:;528:1;529:;530:;531:;532:;533:;533:\
    1;534:;535:;536:;395:10;519:10;415:01001;537:;262:10;328:10;417:00;538:;539:;540:;541:;542\
    :;543:;544:;545:;546:;547:;548:;549:;550:;551:;552:;553:;554:;555:;556:;557:;558:;559:;560\
    :;561:;562:;563:;564:;565:;566:;567:;568:;569:;570:;571:;572:;573:;574:;575:;576:;577:;578\
    :;579:;580:;581:;582:;583:;584:;585:;586:;395:0;519:0;415:001000;537:1;417:100;538:1;262:0\
    \x3b328:0;539:1;540:1;541:1;543:1;542:1;544:1;545:1;546:1;547:1;549:1;548:1;550:1;551:1;55\
    2:1;553:1;555:1;554:1;556:1;557:1;558:1;559:1;560:1;562:1;561:1;563:1;564:1;565:1;566:1;56\
    8:1;567:1;569:1;570:1;571:1;572:1;573:1;575:1;574:1;576:1;577:1;578:1;579:1;580:1;582:1;58\
    1:1;583:1;584:1;585:1;586:1;587:;588:;589:;589:1;590:;590:1;591:;592:;593:;593:1;594:;595:\
    \x3b595:1;596:;597:;598:;598:1;599:;600:;600:1;601:;602:;603:;603:1;604:;605:;606:;606:1;6\
    07:;608:;609:;609:1;610:;611:;611:1;612:;613:;614:;614:1;615:;616:;617:;617:1;618:;619:;62\
    0:;620:1;621:;622:;623:;623:1;624:;625:;626:;626:1;627:;628:;629:;630:;630:1"
/-- The recorded number of reversed routes for row 016. -/
def RouteRow016Reversals : ℕ := 17034054940566832713453833408522

/-- The route validity condition for a column of row 016. -/
abbrev RouteRow016Check (j : Fin 212) : Prop :=
  let route := (RouteRow016[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow016Reversals j.val == 1)
    (16, 16 + j.val) = true

theorem RouteRow016OK : ∀ j : Fin 212, RouteRow016Check j :=
  Scan000325.checkRow (w := 212) RouteRow016 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow016Reversals j == 1)
    (16, 16 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction

/-- The flag-action routes for row index 021. -/
def RouteRow021 : Array (Route 2) := doubleRoutes% "631:;632:;633:;633:0010;633:10010;634:;635\
    :;396:00100;520:00100;263:00100;329:00100;418:1010;539:1010;418:010;539:010;636:;637:;638:\
    \x3b639:;639:1;640:;641:;642:;643:;644:;644:1;645:;646:;647:;648:;649:;649:1;650:;651:;652\
    :;396:10;520:10;418:01001;539:01001;263:10;329:10;418:00;539:00;636:10;637:0010;639:01000;\
    638:0010;639:0010;640:0010;641:0010;642:0010;644:01000;643:0010;644:0010;645:0010;646:0010\
    \x3b647:0010;649:01000;648:0010;649:0010;650:0010;651:0010;652:0010;653:;654:;654:01000;65\
    5:;656:;656:01000;657:;658:;658:01000;659:;660:;661:;661:01000;662:;663:;663:01000;664:;66\
    5:;666:;666:01000;667:;668:;668:01000;669:;670:;671:;672:;672:01000;396:0;520:0;418:001000\
    \x3b539:001000;418:100;539:100;263:0;329:0;636:0;637:10010;639:101000;639:10010;638:10010;\
    640:10010;641:10010;642:10010;644:101000;644:10010;643:10010;645:10010;646:10010;647:10010\
    \x3b649:101000;649:10010;648:10010;650:10010;651:10010;652:10010;653:1;654:1;655:1;654:101\
    000;656:1;656:101000;657:1;658:1;659:1;658:101000;660:1;661:1;661:101000;662:1;663:1;664:1\
    \x3b663:101000;665:1;666:1;666:101000;667:1;668:1;669:1;668:101000;670:1;671:1;672:1;672:1\
    01000;653:0010;655:0010;654:0010;654:10010;656:0010;656:10010;657:0010;659:0010;658:0010;6\
    58:10010;660:0010;661:0010;661:10010;662:0010;664:0010;663:0010;663:10010;665:0010;666:001\
    0;666:10010;667:0010;669:0010;668:0010;668:10010;670:0010;671:0010;672:0010;672:10010;673:\
    \x3b674:;674:0010;674:10010;675:;675:0010;675:10010;676:;677:;677:0010;677:10010;678:;679:\
    \x3b679:0010;679:10010;680:;681:;681:0010;681:10010;682:;683:;683:0010;683:10010;684:;685:\
    \x3b685:0010;685:10010;686:;687:;688:;688:0010;688:10010"
/-- The recorded number of reversed routes for row 021. -/
def RouteRow021Reversals : ℕ := 1265174720149658658504731295616

/-- The route validity condition for a column of row 021. -/
abbrev RouteRow021Check (j : Fin 207) : Prop :=
  let route := (RouteRow021[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow021Reversals j.val == 1)
    (21, 21 + j.val) = true

theorem RouteRow021OK : ∀ j : Fin 207, RouteRow021Check j :=
  Scan000325.checkRow (w := 207) RouteRow021 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow021Reversals j == 1)
    (21, 21 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 022. -/
def RouteRow022 : Array (Route 2) := doubleRoutes% "689:;690:;690:0010;690:10010;691:;692:;398\
    :00100;522:00100;265:00100;331:00100;421:1010;542:1010;421:010;542:010;638:00100;693:;694:\
    \x3b695:;695:1;696:;697:;698:;699:;700:;700:1;701:;702:;703:;704:;705:;705:1;706:;707:;708\
    :;398:10;522:10;421:01001;542:01001;265:10;331:10;421:00;542:00;638:10;693:0010;695:01000;\
    694:10;695:0010;696:0010;697:0010;698:0010;700:01000;699:0010;700:0010;701:0010;702:0010;7\
    03:0010;705:01000;704:0010;705:0010;706:0010;707:0010;708:0010;709:;710:;710:01000;711:;71\
    2:;712:01000;713:;714:;714:01000;715:;716:;717:;717:01000;718:;719:;719:01000;720:;721:;72\
    2:;722:01000;723:;724:;724:01000;725:;726:;727:;728:;728:01000;398:0;522:0;421:001000;542:\
    001000;421:100;542:100;265:0;331:0;638:0;693:10010;695:101000;695:10010;694:0;696:10010;69\
    7:10010;698:10010;700:101000;700:10010;699:10010;701:10010;702:10010;703:10010;705:101000;\
    705:10010;704:10010;706:10010;707:10010;708:10010;709:1;710:1;711:1;710:101000;712:1;712:1\
    01000;713:1;714:1;715:1;714:101000;716:1;717:1;717:101000;718:1;719:1;720:1;719:101000;721\
    :1;722:1;722:101000;723:1;724:1;725:1;724:101000;726:1;727:1;728:1;728:101000;709:0010;711\
    :0010;710:0010;710:10010;712:0010;712:10010;713:0010;715:0010;714:0010;714:10010;716:0010;\
    717:0010;717:10010;718:0010;720:0010;719:0010;719:10010;721:0010;722:0010;722:10010;723:00\
    10;725:0010;724:0010;724:10010;726:0010;727:0010;728:0010;728:10010;729:;730:;730:0010;730\
    :10010;731:;731:0010;731:10010;732:;733:;733:0010;733:10010;734:;735:;735:0010;735:10010;7\
    36:;737:;737:0010;737:10010;738:;739:;739:0010;739:10010;740:;741:;741:0010;741:10010;742:\
    \x3b743:;744:;744:0010;744:10010"
/-- The recorded number of reversed routes for row 022. -/
def RouteRow022Reversals : ℕ := 5703189760987746970423550574528

/-- The route validity condition for a column of row 022. -/
abbrev RouteRow022Check (j : Fin 206) : Prop :=
  let route := (RouteRow022[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow022Reversals j.val == 1)
    (22, 22 + j.val) = true

theorem RouteRow022OK : ∀ j : Fin 206, RouteRow022Check j :=
  Scan000325.checkRow (w := 206) RouteRow022 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow022Reversals j == 1)
    (22, 22 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 023. -/
def RouteRow023 : Array (Route 2) := doubleRoutes% "745:;746:;746:1;747:;748:;397:00100;521:00\
    100;264:00100;330:00100;419:1010;540:1010;419:010;540:010;637:00100;749:;693:00100;750:;75\
    0:1;751:;752:;753:;754:;755:;755:1;756:;757:;758:;759:;760:;760:1;761:;762:;763:;399:10;52\
    3:10;420:01001;541:01001;266:10;332:10;422:00;543:00;639:10;750:10;764:;695:10;765:;766:;7\
    67:;768:;769:;770:;771:;772:;773:;774:;775:;776:;777:;778:;779:;780:;781:;782:;783:;784:;7\
    85:;786:;787:;788:;789:;790:;791:;792:;793:;794:;795:;796:;797:;798:;799:;800:;801:;802:;8\
    03:;804:;805:;806:;807:;808:;399:0;523:0;420:001000;541:001000;422:100;543:100;266:0;332:0\
    \x3b639:0;750:0;764:1;765:1;695:0;766:1;767:1;768:1;769:1;771:1;770:1;772:1;773:1;774:1;77\
    5:1;777:1;776:1;778:1;779:1;780:1;781:1;782:1;784:1;783:1;785:1;786:1;787:1;788:1;790:1;78\
    9:1;791:1;792:1;793:1;794:1;795:1;797:1;796:1;798:1;799:1;800:1;801:1;802:1;804:1;803:1;80\
    5:1;806:1;807:1;808:1;809:;810:;811:;811:1;812:;812:1;813:;814:;815:;815:1;816:;817:;817:1\
    \x3b818:;819:;820:;820:1;821:;822:;822:1;823:;824:;825:;825:1;826:;827:;828:;828:1;829:;83\
    0:;831:;831:1;832:;833:;833:1;834:;835:;836:;836:1;837:;838:;839:;839:1;840:;841:;842:;842\
    :1;843:;844:;845:;845:1;846:;847:;848:;848:1;849:;850:;851:;852:;852:1"
/-- The recorded number of reversed routes for row 023. -/
def RouteRow023Reversals : ℕ := 3168507530550930839983997632480

/-- The route validity condition for a column of row 023. -/
abbrev RouteRow023Check (j : Fin 205) : Prop :=
  let route := (RouteRow023[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow023Reversals j.val == 1)
    (23, 23 + j.val) = true

theorem RouteRow023OK : ∀ j : Fin 205, RouteRow023Check j :=
  Scan000325.checkRow (w := 205) RouteRow023 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow023Reversals j == 1)
    (23, 23 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 026. -/
def RouteRow026 : Array (Route 2) := doubleRoutes% "853:;854:;400:00100;524:00100;267:00100;33\
    3:00100;423:1010;544:1010;423:010;544:010;640:00100;751:00100;696:00100;766:1010;766:010;8\
    55:;856:;857:;858:;859:;859:1;860:;861:;862:;863:;864:;864:1;865:;866:;867:;400:10;524:10;\
    423:01001;544:01001;267:10;333:10;423:00;544:00;640:10;751:10;766:01001;696:10;766:00;855:\
    10;856:0010;857:0010;859:01000;858:0010;859:0010;860:0010;861:0010;862:0010;864:01000;863:\
    0010;864:0010;865:0010;866:0010;867:0010;868:;869:;869:01000;870:;871:;871:01000;872:;873:\
    \x3b873:01000;874:;875:;876:;876:01000;877:;878:;878:01000;879:;880:;881:;881:01000;882:;8\
    83:;883:01000;884:;885:;886:;887:;887:01000;400:0;524:0;423:001000;544:001000;423:100;544:\
    100;267:0;333:0;640:0;751:0;766:001000;766:100;696:0;855:0;856:10010;857:10010;859:101000;\
    859:10010;858:10010;860:10010;861:10010;862:10010;864:101000;864:10010;863:10010;865:10010\
    \x3b866:10010;867:10010;868:1;869:1;870:1;869:101000;871:1;871:101000;872:1;873:1;874:1;87\
    3:101000;875:1;876:1;876:101000;877:1;878:1;879:1;878:101000;880:1;881:1;881:101000;882:1;\
    883:1;884:1;883:101000;885:1;886:1;887:1;887:101000;868:0010;870:0010;869:0010;869:10010;8\
    71:0010;871:10010;872:0010;874:0010;873:0010;873:10010;875:0010;876:0010;876:10010;877:001\
    0;879:0010;878:0010;878:10010;880:0010;881:0010;881:10010;882:0010;884:0010;883:0010;883:1\
    0010;885:0010;886:0010;887:0010;887:10010;888:;889:;889:0010;889:10010;890:;890:0010;890:1\
    0010;891:;892:;892:0010;892:10010;893:;894:;894:0010;894:10010;895:;896:;896:0010;896:1001\
    0;897:;898:;898:0010;898:10010;899:;900:;900:0010;900:10010;901:;902:;903:;903:0010;903:10\
    010"
/-- The recorded number of reversed routes for row 026. -/
def RouteRow026Reversals : ℕ := 1267573228975774082820634345468

/-- The route validity condition for a column of row 026. -/
abbrev RouteRow026Check (j : Fin 202) : Prop :=
  let route := (RouteRow026[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow026Reversals j.val == 1)
    (26, 26 + j.val) = true

theorem RouteRow026OK : ∀ j : Fin 202, RouteRow026Check j :=
  Scan000325.checkRow (w := 202) RouteRow026 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow026Reversals j == 1)
    (26, 26 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction

/-- The flag-action routes for row index 027. -/
def RouteRow027 : Array (Route 2) := doubleRoutes% "904:;401:00100;525:00100;268:00100;334:001\
    00;424:1010;545:1010;424:010;545:010;641:00100;752:00100;697:00100;767:1010;767:010;856:00\
    100;905:;906:;907:;908:;908:1;909:;910:;911:;912:;913:;913:1;914:;915:;916:;401:10;525:10;\
    424:01001;545:01001;268:10;334:10;424:00;545:00;641:10;752:10;767:01001;697:10;767:00;856:\
    10;905:10;906:0010;908:01000;907:0010;908:0010;909:0010;910:0010;911:0010;913:01000;912:00\
    10;913:0010;914:0010;915:0010;916:0010;917:;918:;918:01000;919:;920:;920:01000;921:;922:;9\
    22:01000;923:;924:;925:;925:01000;926:;927:;927:01000;928:;929:;930:;930:01000;931:;932:;9\
    32:01000;933:;934:;935:;936:;936:01000;401:0;525:0;424:001000;545:001000;424:100;545:100;2\
    68:0;334:0;641:0;752:0;767:001000;767:100;697:0;856:0;905:0;906:10010;908:101000;908:10010\
    \x3b907:10010;909:10010;910:10010;911:10010;913:101000;913:10010;912:10010;914:10010;915:1\
    0010;916:10010;917:1;918:1;919:1;918:101000;920:1;920:101000;921:1;922:1;923:1;922:101000;\
    924:1;925:1;925:101000;926:1;927:1;928:1;927:101000;929:1;930:1;930:101000;931:1;932:1;933\
    :1;932:101000;934:1;935:1;936:1;936:101000;917:0010;919:0010;918:0010;918:10010;920:0010;9\
    20:10010;921:0010;923:0010;922:0010;922:10010;924:0010;925:0010;925:10010;926:0010;928:001\
    0;927:0010;927:10010;929:0010;930:0010;930:10010;931:0010;933:0010;932:0010;932:10010;934:\
    0010;935:0010;936:0010;936:10010;937:;938:;938:0010;938:10010;939:;939:0010;939:10010;940:\
    \x3b941:;941:0010;941:10010;942:;943:;943:0010;943:10010;944:;945:;945:0010;945:10010;946:\
    \x3b947:;947:0010;947:10010;948:;949:;949:0010;949:10010;950:;951:;952:;952:0010;952:10010"
/-- The recorded number of reversed routes for row 027. -/
def RouteRow027Reversals : ℕ := 1267611914602001750954761814014

/-- The route validity condition for a column of row 027. -/
abbrev RouteRow027Check (j : Fin 201) : Prop :=
  let route := (RouteRow027[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow027Reversals j.val == 1)
    (27, 27 + j.val) = true

theorem RouteRow027OK : ∀ j : Fin 201, RouteRow027Check j :=
  Scan000325.checkRow (w := 201) RouteRow027 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow027Reversals j == 1)
    (27, 27 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 043. -/
def RouteRow043 : Array (Route 2) := doubleRoutes% "953:;954:;955:;955:1;956:;957:;958:;959:;9\
    60:;960:1;961:;962:;963:;439:10;560:10;440:01001;561:01001;281:10;347:10;468:00;589:00;654\
    :10;782:10;783:01001;710:10;811:00;869:10;918:10;964:;965:;966:;967:;968:;969:;970:;971:;9\
    72:;973:;974:;975:;976:;977:;966:1010;978:;979:;980:;981:;982:;983:;984:;985:;986:;987:;98\
    8:;989:;990:;991:;992:;993:;994:;995:;996:;997:;998:;999:;1000:;1001:;1002:;1003:;439:0;56\
    0:0;440:001000;561:001000;468:100;589:100;281:0;347:0;654:0;782:0;783:001000;811:100;710:0\
    \x3b869:0;918:0;964:1;965:1;967:1;966:1;968:1;969:1;970:1;971:1;973:1;972:1;974:1;975:1;97\
    6:1;977:1;966:010;979:1;978:1;980:1;981:1;982:1;983:1;985:1;984:1;986:1;987:1;988:1;989:1;\
    990:1;992:1;991:1;993:1;994:1;995:1;996:1;997:1;999:1;998:1;1000:1;1001:1;1002:1;1003:1;10\
    04:;1005:;1006:;1006:1;1007:;1007:1;1008:;1009:;1010:;1010:1;1011:;1012:;1012:1;1013:;1014\
    :;1015:;1015:1;1016:;1017:;1017:1;1018:;1019:;1020:;1020:1;1021:;1022:;1023:;1023:1;1024:;\
    1025:;1026:;1026:1;1027:;1028:;1028:1;1029:;1030:;1031:;1031:1;1032:;1033:;1034:;1034:1;10\
    35:;1036:;1037:;1037:1;1038:;1039:;1040:;1040:1;1041:;1042:;1043:;1043:1;1044:;1045:;1046:\
    \x3b1047:;1047:1"
/-- The recorded number of reversed routes for row 043. -/
def RouteRow043Reversals : ℕ := 316931992279875378480580386816

/-- The route validity condition for a column of row 043. -/
abbrev RouteRow043Check (j : Fin 185) : Prop :=
  let route := (RouteRow043[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow043Reversals j.val == 1)
    (43, 43 + j.val) = true

theorem RouteRow043OK : ∀ j : Fin 185, RouteRow043Check j :=
  Scan000325.checkRow (w := 185) RouteRow043 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow043Reversals j == 1)
    (43, 43 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 045. -/
def RouteRow045 : Array (Route 2) := doubleRoutes% "1048:;1049:;1050:;1050:00100;1051:;1051:00\
    100;1052:;1053:;1054:;1055:;1055:00100;438:10;559:10;438:01001;559:01001;280:10;346:10;466\
    :00;587:00;653:10;781:10;781:01001;709:10;809:00;868:10;917:10;965:01000;1056:;977:10;1057\
    :;1058:;1059:;1060:;1061:;1062:;1063:;1064:;1065:;1066:;1056:1010;965:1010;977:01001;1057:\
    00100;1058:00100;1059:00100;1061:00100;1060:00100;1062:00100;1063:00100;1064:00100;1065:00\
    100;1066:00100;1067:;1067:00100;1068:;1069:;1070:;1070:00100;1071:;1072:;1072:00100;1073:;\
    1074:;1075:;1076:;1076:00100;1077:;441:0;562:0;441:001000;562:001000;467:100;588:100;282:0\
    \x3b348:0;655:0;784:0;784:001000;810:100;711:0;870:0;919:0;967:101000;1057:101000;1078:;97\
    9:0;1079:;1080:;1081:;1082:;1083:;1084:;1085:;1086:;1087:;1057:010;967:010;1078:1000;979:0\
    01000;1079:00100;1080:00100;1082:00100;1081:00100;1083:00100;1084:00100;1085:00100;1086:00\
    100;1087:00100;1088:;1088:00100;1089:;1090:;1091:;1091:00100;1092:;1093:;1093:00100;1094:;\
    1095:;1096:;1097:;1097:00100;1098:;1099:;1099:001;1004:00;1005:100;1100:;1101:;1102:;1102:\
    00100;1103:;1104:;1105:;1106:;1107:;1108:;1109:;1110:;1111:;1112:;1113:;1114:;1115:;1116:;\
    1117:;1118:;1119:;1120:;1121:;1122:;1109:00100;1108:00100;1110:00100;1111:00100;1112:00100\
    \x3b1113:00100;1114:00100;1116:00100;1115:00100;1117:00100;1118:00100;1119:00100;1120:0010\
    0;1121:00100;1122:00100;1123:;1123:00100;1124:;1125:;1126:;1126:00100;1127:;1128:;1129:;11\
    29:00100;1130:;1131:;1132:;1133:;1133:00100;1134:;1135:"
/-- The recorded number of reversed routes for row 045. -/
def RouteRow045Reversals : ℕ := 148873536122179824913976476162381051904

/-- The route validity condition for a column of row 045. -/
abbrev RouteRow045Check (j : Fin 183) : Prop :=
  let route := (RouteRow045[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow045Reversals j.val == 1)
    (45, 45 + j.val) = true

theorem RouteRow045OK : ∀ j : Fin 183, RouteRow045Check j :=
  Scan000325.checkRow (w := 183) RouteRow045 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow045Reversals j == 1)
    (45, 45 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 047. -/
def RouteRow047 : Array (Route 2) := doubleRoutes% "1136:;1137:;1138:;1139:;1140:;1140:1;1141:\
    \x3b1142:;1143:;442:10;563:10;443:01001;564:01001;283:10;349:10;469:00;590:00;656:10;785:1\
    0;786:01001;712:10;812:00;871:10;920:10;968:01000;1058:01000;980:10;1079:0010;1144:;1145:;\
    1146:;1147:;1148:;1149:;1150:;1151:;1152:;1059:1010;969:1010;981:01001;1080:000;1145:1010;\
    1153:;1154:;1155:;1156:;1157:;1158:;1159:;1160:;1161:;1162:;1163:;1164:;1165:;1166:;1167:;\
    1168:;1169:;1170:;1171:;1172:;1173:;1174:;1175:;442:0;563:0;443:001000;564:001000;469:100;\
    590:100;283:0;349:0;656:0;785:0;786:001000;812:100;712:0;871:0;920:0;968:101000;1058:10100\
    0;1079:10010;980:0;1144:1;1145:1;1146:1;1147:1;1149:1;1148:1;1150:1;1151:1;1152:1;1059:010\
    \x3b969:010;1080:1000;981:001000;1145:010;1153:1;1154:1;1155:1;1157:1;1156:1;1158:1;1159:1\
    \x3b1160:1;1161:1;1162:1;1164:1;1163:1;1165:1;1166:1;1167:1;1168:1;1169:1;1171:1;1170:1;11\
    72:1;1173:1;1174:1;1175:1;1100:00;1101:001;1007:00;1007:100;1176:;1176:1;1177:;1178:;1179:\
    \x3b1179:1;1180:;1181:;1181:1;1182:;1183:;1184:;1184:1;1185:;1186:;1186:1;1187:;1188:;1189\
    :;1189:1;1190:;1191:;1192:;1192:1;1193:;1194:;1195:;1195:1;1196:;1197:;1197:1;1198:;1199:;\
    1200:;1200:1;1201:;1202:;1203:;1203:1;1204:;1205:;1206:;1206:1;1207:;1208:;1209:;1209:1;12\
    10:;1211:;1212:;1212:1;1213:;1214:;1215:;1216:;1216:1"
/-- The recorded number of reversed routes for row 047. -/
def RouteRow047Reversals : ℕ := 39876840180575948706108870163645332992

/-- The route validity condition for a column of row 047. -/
abbrev RouteRow047Check (j : Fin 181) : Prop :=
  let route := (RouteRow047[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow047Reversals j.val == 1)
    (47, 47 + j.val) = true

theorem RouteRow047OK : ∀ j : Fin 181, RouteRow047Check j :=
  Scan000325.checkRow (w := 181) RouteRow047 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow047Reversals j == 1)
    (47, 47 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction

/-- The flag-action routes for row index 049. -/
def RouteRow049 : Array (Route 2) := doubleRoutes% "1217:;1218:;1219:;1219:1;1220:;1221:;1222:\
    \x3b445:10;566:10;446:01001;567:01001;285:10;351:10;472:00;593:00;658:10;788:10;789:01001;\
    714:10;815:00;873:10;922:10;970:01000;1060:01000;983:10;1081:0010;1146:01000;1155:10;1223:\
    \x3b1224:;1225:;1226:;1227:;1228:;1229:;1062:1010;972:1010;984:01001;1084:000;1148:1010;11\
    56:01001;1230:;1225:1010;1231:;1232:;1233:;1234:;1235:;1236:;1237:;1238:;1239:;1240:;1241:\
    \x3b1242:;1243:;1244:;1245:;1246:;1247:;1248:;1249:;1250:;445:0;566:0;446:001000;567:00100\
    0;472:100;593:100;285:0;351:0;658:0;788:0;789:001000;815:100;714:0;873:0;922:0;970:101000;\
    1060:101000;1081:10010;983:0;1146:101000;1155:0;1223:1;1224:1;1226:1;1225:1;1227:1;1228:1;\
    1229:1;1062:010;972:010;1084:1000;984:001000;1148:010;1156:001000;1230:1;1225:010;1232:1;1\
    231:1;1233:1;1234:1;1235:1;1236:1;1237:1;1239:1;1238:1;1240:1;1241:1;1242:1;1243:1;1244:1;\
    1246:1;1245:1;1247:1;1248:1;1249:1;1250:1;1103:00;1104:001;1010:00;1010:100;1179:00;1179:1\
    00;1251:;1252:;1253:;1253:1;1254:;1255:;1255:1;1256:;1257:;1258:;1258:1;1259:;1260:;1260:1\
    \x3b1261:;1262:;1263:;1263:1;1264:;1265:;1266:;1266:1;1267:;1268:;1269:;1269:1;1270:;1271:\
    \x3b1271:1;1272:;1273:;1274:;1274:1;1275:;1276:;1277:;1277:1;1278:;1279:;1280:;1280:1;1281\
    :;1282:;1283:;1283:1;1284:;1285:;1286:;1286:1;1287:;1288:;1289:;1290:;1290:1"
/-- The recorded number of reversed routes for row 049. -/
def RouteRow049Reversals : ℕ := 41870682340137287807375656003215294336

/-- The route validity condition for a column of row 049. -/
abbrev RouteRow049Check (j : Fin 179) : Prop :=
  let route := (RouteRow049[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow049Reversals j.val == 1)
    (49, 49 + j.val) = true

theorem RouteRow049OK : ∀ j : Fin 179, RouteRow049Check j :=
  Scan000325.checkRow (w := 179) RouteRow049 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow049Reversals j == 1)
    (49, 49 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 051. -/
def RouteRow051 : Array (Route 2) := doubleRoutes% "1291:;1292:;1293:;1294:;1294:00100;444:10;565:\
    10;444:01001;565:01001;284:10;350:10;470:00;591:00;657:10;787:10;787:01001;713:10;813:00;872:1\
    0;921:10;971:01000;1061:01000;982:10;1082:0010;1147:01000;1154:10;1224:01000;1295:;1230:10;129\
    6:;1297:;1298:;1299:;1061:1010;971:1010;982:01001;1082:000;1147:1010;1154:01001;1295:1010;1224\
    :1010;1230:01001;1296:00100;1297:00100;1298:00100;1299:00100;1300:;1300:00100;1301:;1302:;1303\
    :;1303:00100;1304:;1305:;1305:00100;1306:;1307:;1308:;1309:;1309:00100;1310:;447:0;568:0;447:0\
    01000;568:001000;471:100;592:100;286:0;352:0;659:0;790:0;790:001000;814:100;715:0;874:0;923:0;\
    973:101000;1063:101000;1083:10010;985:0;1149:101000;1157:0;1226:101000;1296:101000;1311:;1232:\
    0;1312:;1313:;1314:;1063:010;973:010;1083:1000;985:001000;1149:010;1157:001000;1296:010;1226:0\
    10;1311:1000;1232:001000;1312:00100;1313:00100;1314:00100;1315:;1315:00100;1316:;1317:;1318:;1\
    318:00100;1319:;1320:;1320:00100;1321:;1322:;1323:;1324:;1324:00100;1325:;1102:00;1102:001;100\
    8:00;1009:100;1177:00;1178:100;1326:;1326:001;1251:00;1252:100;1327:;1328:;1329:;1330:;1331:;1\
    332:;1333:;1334:;1335:;1336:;1337:;1338:;1339:;1340:;1341:;1342:;1343:;1344:;1331:00100;1330:0\
    0100;1332:00100;1333:00100;1334:00100;1335:00100;1336:00100;1338:00100;1337:00100;1339:00100;1\
    340:00100;1341:00100;1342:00100;1343:00100;1344:00100;1345:;1345:00100;1346:;1347:;1348:;1348:\
    00100;1349:;1350:;1351:;1351:00100;1352:;1353:;1354:;1355:;1355:00100;1356:;1357:"
/-- The recorded number of reversed routes for row 051. -/
def RouteRow051Reversals : ℕ := 159341206627981148795851545543039778784

/-- The route validity condition for a column of row 051. -/
abbrev RouteRow051Check (j : Fin 177) : Prop :=
  let route := (RouteRow051[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow051Reversals j.val == 1)
    (51, 51 + j.val) = true

theorem RouteRow051OK : ∀ j : Fin 177, RouteRow051Check j :=
  Scan000325.checkRow (w := 177) RouteRow051 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow051Reversals j == 1)
    (51, 51 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 053. -/
def RouteRow053 : Array (Route 2) := doubleRoutes% "1358:;1359:;1359:00100;448:10;569:10;448:0\
    1001;569:01001;287:10;353:10;473:00;594:00;660:10;791:10;791:01001;716:10;816:00;875:10;92\
    4:10;974:01000;1064:01000;986:10;1085:0010;1150:01000;1158:10;1227:01000;1297:01000;1233:1\
    0;1312:0010;1360:;1361:;1362:;1064:1010;974:1010;986:01001;1085:000;1150:1010;1158:01001;1\
    297:1010;1227:1010;1233:01001;1312:000;1360:1010;1361:00100;1362:00100;1363:;1363:00100;13\
    64:;1365:;1366:;1366:00100;1367:;1368:;1368:00100;1369:;1370:;1371:;1372:;1372:00100;1373:\
    \x3b448:0;569:0;448:001000;569:001000;473:100;594:100;287:0;353:0;660:0;791:0;791:001000;8\
    16:100;716:0;875:0;924:0;974:101000;1064:101000;1085:10010;986:0;1150:101000;1158:0;1227:1\
    01000;1297:101000;1312:10010;1233:0;1360:1;1361:1;1362:1;1064:010;974:010;1085:1000;986:00\
    1000;1150:010;1158:001000;1297:010;1227:010;1312:1000;1233:001000;1360:010;1361:100100;136\
    2:100100;1363:1;1363:100100;1365:1;1364:1;1366:1;1366:100100;1367:1;1368:1;1368:100100;137\
    0:1;1369:1;1371:1;1372:1;1372:100100;1373:1;1105:00;1105:001;1011:00;1011:100;1180:00;1180\
    :100;1327:00;1327:001;1254:00;1254:100;1374:;1375:;1375:1;1376:;1377:;1378:;1378:1;1379:;1\
    380:;1380:1;1381:;1382:;1383:;1383:1;1384:;1385:;1386:;1386:1;1377:00100;1376:00100;1378:0\
    0100;1378:100100;1379:00100;1380:00100;1380:100100;1382:00100;1381:00100;1383:00100;1383:1\
    00100;1384:00100;1385:00100;1386:00100;1386:100100;1387:;1387:00100;1388:;1388:1;1389:;138\
    9:00100;1390:;1390:1;1391:;1391:00100;1392:;1392:1;1393:;1394:;1394:00100;1395:;1395:1"
/-- The recorded number of reversed routes for row 053. -/
def RouteRow053Reversals : ℕ := 42493757807026279676577637508810014712

/-- The route validity condition for a column of row 053. -/
abbrev RouteRow053Check (j : Fin 175) : Prop :=
  let route := (RouteRow053[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow053Reversals j.val == 1)
    (53, 53 + j.val) = true

theorem RouteRow053OK : ∀ j : Fin 175, RouteRow053Check j :=
  Scan000325.checkRow (w := 175) RouteRow053 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow053Reversals j == 1)
    (53, 53 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 054. -/
def RouteRow054 : Array (Route 2) := doubleRoutes% "1396:;1397:;449:10;570:10;450:01001;571:01\
    001;288:10;354:10;474:00;595:00;661:10;792:10;793:01001;717:10;817:00;876:10;925:10;975:01\
    000;1065:01000;987:10;1086:0010;1151:01000;1159:10;1228:01000;1298:01000;1234:10;1313:0010\
    \x3b1361:01000;1398:;1399:;1066:1010;976:1010;988:01001;1087:000;1152:1010;1160:01001;1299\
    :1010;1229:1010;1235:01001;1314:000;1362:1010;1399:1010;1400:;1401:;1402:;1403:;1404:;1405\
    :;1406:;1407:;1408:;1409:;1410:;1411:;1412:;1413:;1414:;1415:;449:0;570:0;450:001000;571:0\
    01000;474:100;595:100;288:0;354:0;661:0;792:0;793:001000;817:100;717:0;876:0;925:0;975:101\
    000;1065:101000;1086:10010;987:0;1151:101000;1159:0;1228:101000;1298:101000;1313:10010;123\
    4:0;1361:101000;1398:1;1399:1;1066:010;976:010;1087:1000;988:001000;1152:010;1160:001000;1\
    299:010;1229:010;1314:1000;1235:001000;1362:010;1399:010;1400:1;1401:1;1402:1;1404:1;1403:\
    1;1405:1;1406:1;1407:1;1408:1;1409:1;1411:1;1410:1;1412:1;1413:1;1414:1;1415:1;1106:00;110\
    7:001;1012:00;1012:100;1181:00;1181:100;1328:00;1329:001;1255:00;1255:100;1375:00;1416:;14\
    16:1;1417:;1418:;1419:;1419:1;1420:;1421:;1421:1;1422:;1423:;1424:;1424:1;1425:;1426:;1427\
    :;1427:1;1428:;1429:;1430:;1430:1;1431:;1432:;1432:1;1433:;1434:;1435:;1435:1;1436:;1437:;\
    1438:;1438:1;1439:;1440:;1441:;1441:1;1442:;1443:;1444:;1444:1;1445:;1446:;1447:;1447:1;14\
    48:;1449:;1450:;1451:;1451:1"
/-- The recorded number of reversed routes for row 054. -/
def RouteRow054Reversals : ℕ := 42514526994537790239835326138533543932

/-- The route validity condition for a column of row 054. -/
abbrev RouteRow054Check (j : Fin 174) : Prop :=
  let route := (RouteRow054[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow054Reversals j.val == 1)
    (54, 54 + j.val) = true

theorem RouteRow054OK : ∀ j : Fin 174, RouteRow054Check j :=
  Scan000325.checkRow (w := 174) RouteRow054 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow054Reversals j == 1)
    (54, 54 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction

/-- The flag-action routes for row index 097. -/
def RouteRow097 : Array (Route 2) := doubleRoutes% "1452:;1453:;1453:10;1454:;1455:;1456:;1456\
    :01000;1457:;1458:;1458:01000;1459:;1460:;1461:;1462:;1462:01000;487:0;608:0;488:001000;60\
    9:001000;488:100;609:100;301:0;367:0;674:0;830:0;831:001000;831:100;730:0;889:0;938:0;1013\
    :10010;1108:101000;1108:10010;1025:0;1182:10010;1194:0;1256:10010;1330:101000;1330:10010;1\
    268:0;1376:10010;1417:10010;1429:0;1110:010;1015:010;1111:1000;1026:001000;1184:010;1195:0\
    01000;1332:010;1258:010;1333:1000;1269:001000;1378:010;1419:010;1430:001000;1463:;1464:;14\
    65:;1466:;1467:;1468:;1469:;1470:;1471:;1472:;1473:;1474:;1475:;1476:;1477:;1110:00;1111:0\
    01;1015:00;1026:100;1184:00;1195:100;1332:00;1333:001;1258:00;1269:100;1378:00;1419:00;143\
    0:100;1463:0010;1465:01000;1464:101;1466:01000;1467:01000;1468:01000;1469:01000;1470:01000\
    \x3b1472:01000;1471:01000;1473:01000;1474:01000;1475:01000;1476:01000;1477:01000;1478:;146\
    6:000;1466:0100;1479:;1480:;1480:01000;1481:;1482:;1483:;1483:01000;1484:;1485:;1486:;1486\
    :01000;1487:;1488:;1489:;1489:01000;1490:;1491:;1492:;1492:01000;1493:;1494:;1495:;1495:01\
    000;1496:;1497:;1498:;1499:;1499:01000;1500:"
/-- The recorded number of reversed routes for row 097. -/
def RouteRow097Reversals : ℕ := 3803067855202260025050096697348

/-- The route validity condition for a column of row 097. -/
abbrev RouteRow097Check (j : Fin 131) : Prop :=
  let route := (RouteRow097[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow097Reversals j.val == 1)
    (97, 97 + j.val) = true

theorem RouteRow097OK : ∀ j : Fin 131, RouteRow097Check j :=
  Scan000325.checkRow (w := 131) RouteRow097 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow097Reversals j == 1)
    (97, 97 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 100. -/
def RouteRow100 : Array (Route 2) := doubleRoutes% "1501:;1502:;1502:1010;1502:10;1503:;1503:1010;\
    1503:10;1504:;1505:;1506:;1506:1010;1506:10;486:0;607:0;486:10100;607:10100;486:100;607:100;30\
    0:0;366:0;673:0;829:0;829:10100;829:100;729:0;888:0;937:0;1014:10010;1109:101000;1109:10010;10\
    24:0;1183:10010;1193:0;1257:10010;1331:101000;1331:10010;1267:0;1377:10010;1418:10010;1428:0;1\
    109:010;1014:010;1109:1000;1024:10100;1183:010;1193:10100;1331:010;1257:010;1331:1000;1267:101\
    00;1377:010;1418:010;1428:10100;1465:1;1465:100100;1507:;1478:0;1508:;1508:00100;1509:;1510:;1\
    510:00100;1511:;1512:;1513:;1514:;1514:00100;1515:;1109:00;1109:001;1014:00;1024:100;1183:00;1\
    193:100;1331:00;1331:001;1257:00;1267:100;1377:00;1418:00;1428:100;1465:0010;1507:10;1465:101;\
    1478:01;1508:01000;1508:10;1509:10;1510:01000;1511:10;1510:10;1512:10;1513:10;1514:01000;1514:\
    10;1515:10;1507:000;1465:000;1465:0100;1478:1001;1508:1010;1508:01001;1509:1010;1511:1010;1510\
    :1010;1510:01001;1512:1010;1513:1010;1514:1010;1514:01001;1515:1010;1516:;1516:1010;1516:10;15\
    17:;1518:;1518:1010;1518:10;1519:;1520:;1520:1010;1520:10;1521:;1522:;1523:;1523:1010;1523:10;\
    1524:"
/-- The recorded number of reversed routes for row 100. -/
def RouteRow100Reversals : ℕ := 1188456287341874454731755089920

/-- The route validity condition for a column of row 100. -/
abbrev RouteRow100Check (j : Fin 128) : Prop :=
  let route := (RouteRow100[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow100Reversals j.val == 1)
    (100, 100 + j.val) = true

theorem RouteRow100OK : ∀ j : Fin 128, RouteRow100Check j :=
  Scan000325.checkRow (w := 128) RouteRow100 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow100Reversals j == 1)
    (100, 100 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 101. -/
def RouteRow101 : Array (Route 2) := doubleRoutes% "1525:;1526:;1526:10;1527:;1528:;1528:01000\
    \x3b1529:;1530:;1531:;1532:;1532:01000;489:0;610:0;490:001000;611:001000;490:100;611:100;3\
    02:0;368:0;675:0;832:0;833:001000;833:100;731:0;890:0;939:0;1016:10010;1112:101000;1112:10\
    010;1027:0;1185:10010;1196:0;1259:10010;1334:101000;1334:10010;1270:0;1379:10010;1420:1001\
    0;1431:0;1113:010;1017:010;1114:1000;1028:001000;1186:010;1197:001000;1335:010;1260:010;13\
    36:1000;1271:001000;1380:010;1421:010;1432:001000;1467:1;1468:100100;1508:1;1480:0;1533:;1\
    534:;1535:;1536:;1537:;1538:;1539:;1540:;1541:;1542:;1543:;1113:00;1114:001;1017:00;1028:1\
    00;1186:00;1197:100;1335:00;1336:001;1260:00;1271:100;1380:00;1421:00;1432:100;1467:0010;1\
    508:0010;1468:101;1480:01;1533:0010;1534:101;1535:01000;1536:01000;1538:01000;1537:01000;1\
    539:01000;1540:01000;1541:01000;1542:01000;1543:01000;1509:000;1469:000;1469:0100;1481:100\
    1;1535:000;1535:0100;1544:;1545:;1546:;1546:01000;1547:;1548:;1549:;1549:01000;1550:;1551:\
    \x3b1552:;1552:01000;1553:;1554:;1555:;1555:01000;1556:;1557:;1558:;1558:01000;1559:;1560:\
    \x3b1561:;1562:;1562:01000;1563:"
/-- The recorded number of reversed routes for row 101. -/
def RouteRow101Reversals : ℕ := 2495764490304280075468177143812

/-- The route validity condition for a column of row 101. -/
abbrev RouteRow101Check (j : Fin 127) : Prop :=
  let route := (RouteRow101[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow101Reversals j.val == 1)
    (101, 101 + j.val) = true

theorem RouteRow101OK : ∀ j : Fin 127, RouteRow101Check j :=
  Scan000325.checkRow (w := 127) RouteRow101 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow101Reversals j == 1)
    (101, 101 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 104. -/
def RouteRow104 : Array (Route 2) := doubleRoutes% "1564:;1565:;1565:10;1566:;1567:;1568:;1569:;15\
    69:01000;492:0;613:0;493:001000;614:001000;493:100;614:100;304:0;370:0;677:0;835:0;836:001000;\
    836:100;733:0;892:0;941:0;1018:10010;1115:101000;1115:10010;1030:0;1187:10010;1199:0;1261:1001\
    0;1337:101000;1337:10010;1273:0;1381:10010;1422:10010;1434:0;1117:010;1020:010;1118:1000;1031:\
    001000;1189:010;1200:001000;1339:010;1263:010;1340:1000;1274:001000;1383:010;1424:010;1435:001\
    000;1470:1;1471:100100;1510:1;1483:0;1536:1;1537:100100;1546:0;1570:;1571:;1572:;1573:;1574:;1\
    575:;1576:;1577:;1117:00;1118:001;1020:00;1031:100;1189:00;1200:100;1339:00;1340:001;1263:00;1\
    274:100;1383:00;1424:00;1435:100;1470:0010;1510:0010;1471:101;1483:01;1536:0010;1537:101;1546:\
    01;1570:0010;1572:01000;1571:101;1573:01000;1574:01000;1575:01000;1576:01000;1577:01000;1512:0\
    00;1473:000;1473:0100;1484:1001;1539:000;1539:0100;1547:1001;1578:;1573:000;1573:0100;1579:;15\
    80:;1581:;1581:01000;1582:;1583:;1584:;1584:01000;1585:;1586:;1587:;1587:01000;1588:;1589:;159\
    0:;1590:01000;1591:;1592:;1593:;1594:;1594:01000;1595:"
/-- The recorded number of reversed routes for row 104. -/
def RouteRow104Reversals : ℕ := 4431941397501969702059964890884

/-- The route validity condition for a column of row 104. -/
abbrev RouteRow104Check (j : Fin 124) : Prop :=
  let route := (RouteRow104[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow104Reversals j.val == 1)
    (104, 104 + j.val) = true

theorem RouteRow104OK : ∀ j : Fin 124, RouteRow104Check j :=
  Scan000325.checkRow (w := 124) RouteRow104 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow104Reversals j == 1)
    (104, 104 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block300
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction

/-- The flag-action routes for row index 107. -/
def RouteRow107 : Array (Route 2) := doubleRoutes% "1596:;1597:;1598:;1598:1010;1598:10;491:0;612:\
    0;491:10100;612:10100;491:100;612:100;303:0;369:0;676:0;834:0;834:10100;834:100;732:0;891:0;94\
    0:0;1019:10010;1116:101000;1116:10010;1029:0;1188:10010;1198:0;1262:10010;1338:101000;1338:100\
    10;1272:0;1382:10010;1423:10010;1433:0;1116:010;1019:010;1116:1000;1029:10100;1188:010;1198:10\
    100;1338:010;1262:010;1338:1000;1272:10100;1382:010;1423:010;1433:10100;1472:1;1472:100100;151\
    1:1;1482:0;1538:1;1538:100100;1545:0;1572:1;1572:100100;1599:;1578:0;1600:;1601:;1601:00100;16\
    02:;1116:00;1116:001;1019:00;1029:100;1188:00;1198:100;1338:00;1338:001;1262:00;1272:100;1382:\
    00;1423:00;1433:100;1472:0010;1511:101;1472:101;1482:01;1538:0010;1538:101;1545:01;1572:0010;1\
    599:10;1572:101;1578:01;1600:10;1601:01000;1601:10;1602:10;1511:000;1472:000;1472:0100;1482:10\
    01;1538:000;1538:0100;1545:1001;1599:000;1572:000;1572:0100;1578:1001;1600:1010;1601:1010;1601\
    :01001;1602:1010;1603:;1603:1010;1603:10;1604:;1605:;1605:1010;1605:10;1606:;1607:;1607:1010;1\
    607:10;1608:;1609:;1610:;1610:1010;1610:10;1611:"
/-- The recorded number of reversed routes for row 107. -/
def RouteRow107Reversals : ℕ := 1267065480129338164357988614112

/-- The route validity condition for a column of row 107. -/
abbrev RouteRow107Check (j : Fin 121) : Prop :=
  let route := (RouteRow107[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow107Reversals j.val == 1)
    (107, 107 + j.val) = true

theorem RouteRow107OK : ∀ j : Fin 121, RouteRow107Check j :=
  Scan000325.checkRow (w := 121) RouteRow107 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow107Reversals j == 1)
    (107, 107 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 108. -/
def RouteRow108 : Array (Route 2) := doubleRoutes% "1612:;1613:;1613:1010;1613:10;494:0;615:0;494:\
    10100;615:10100;494:100;615:100;305:0;371:0;678:0;837:0;837:10100;837:100;734:0;893:0;942:0;10\
    21:10010;1119:101000;1119:10010;1032:0;1190:10010;1201:0;1264:10010;1341:101000;1341:10010;127\
    5:0;1384:10010;1425:10010;1436:0;1119:010;1021:010;1119:1000;1032:10100;1190:010;1201:10100;13\
    41:010;1264:010;1341:1000;1275:10100;1384:010;1425:010;1436:10100;1474:1;1474:100100;1513:1;14\
    85:0;1540:1;1540:100100;1548:0;1574:1;1574:100100;1600:1;1580:0;1614:;1615:;1615:00100;1616:;1\
    119:00;1119:001;1021:00;1032:100;1190:00;1201:100;1341:00;1341:001;1264:00;1275:100;1384:00;14\
    25:00;1436:100;1474:0010;1513:101;1474:101;1485:01;1540:0010;1540:101;1548:01;1574:0010;1600:1\
    01;1574:101;1580:01;1614:10;1615:01000;1615:10;1616:10;1513:000;1474:000;1474:0100;1485:1001;1\
    540:000;1540:0100;1548:1001;1600:000;1574:000;1574:0100;1580:1001;1614:000;1615:1010;1615:0100\
    1;1616:1010;1617:;1617:1010;1617:10;1618:;1619:;1619:1010;1619:10;1620:;1621:;1621:1010;1621:1\
    0;1622:;1623:;1624:;1624:1010;1624:10;1625:"
/-- The recorded number of reversed routes for row 108. -/
def RouteRow108Reversals : ℕ := 1267360458030441026584204804080

/-- The route validity condition for a column of row 108. -/
abbrev RouteRow108Check (j : Fin 120) : Prop :=
  let route := (RouteRow108[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow108Reversals j.val == 1)
    (108, 108 + j.val) = true

theorem RouteRow108OK : ∀ j : Fin 120, RouteRow108Check j :=
  Scan000325.checkRow (w := 120) RouteRow108 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow108Reversals j == 1)
    (108, 108 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 109. -/
def RouteRow109 : Array (Route 2) := doubleRoutes% "1626:;1627:;1627:10;495:0;616:0;496:001000;617\
    :001000;496:100;617:100;306:0;372:0;679:0;838:0;839:001000;839:100;735:0;894:0;943:0;1022:1001\
    0;1120:101000;1120:10010;1033:0;1191:10010;1202:0;1265:10010;1342:101000;1342:10010;1276:0;138\
    5:10010;1426:10010;1437:0;1121:010;1023:010;1122:1000;1034:001000;1192:010;1203:001000;1343:01\
    0;1266:010;1344:1000;1277:001000;1386:010;1427:010;1438:001000;1475:1;1476:100100;1514:1;1486:\
    0;1541:1;1542:100100;1549:0;1575:1;1576:100100;1601:1;1581:0;1615:1;1628:;1629:;1630:;1121:00;\
    1122:001;1023:00;1034:100;1192:00;1203:100;1343:00;1344:001;1266:00;1277:100;1386:00;1427:00;1\
    438:100;1475:0010;1514:0010;1476:101;1486:01;1541:0010;1542:101;1549:01;1575:0010;1601:0010;15\
    76:101;1581:01;1615:0010;1628:0010;1629:101;1630:01000;1515:000;1477:000;1477:0100;1487:1001;1\
    543:000;1543:0100;1550:1001;1602:000;1577:000;1577:0100;1582:1001;1616:000;1630:000;1630:0100;\
    1631:;1632:;1633:;1633:01000;1634:;1635:;1636:;1636:01000;1637:;1638:;1639:;1639:01000;1640:;1\
    641:;1642:;1643:;1643:01000;1644:"
/-- The recorded number of reversed routes for row 109. -/
def RouteRow109Reversals : ℕ := 2535223829203499063567959719932

/-- The route validity condition for a column of row 109. -/
abbrev RouteRow109Check (j : Fin 119) : Prop :=
  let route := (RouteRow109[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow109Reversals j.val == 1)
    (109, 109 + j.val) = true

theorem RouteRow109OK : ∀ j : Fin 119, RouteRow109Check j :=
  Scan000325.checkRow (w := 119) RouteRow109 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow109Reversals j == 1)
    (109, 109 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 211. -/
def RouteRow211 : Array (Route 2) := doubleRoutes% "1645:;1646:;1646:10;1646:0;1647:;1648:;1648:00\
    10;1648:10010;1649:;1650:;1650:0010;1650:10010;1651:;1652:;1653:;1653:0010;1653:10010"
/-- The recorded number of reversed routes for row 211. -/
def RouteRow211Reversals : ℕ := 12

/-- The route validity condition for a column of row 211. -/
abbrev RouteRow211Check (j : Fin 17) : Prop :=
  let route := (RouteRow211[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow211Reversals j.val == 1)
    (211, 211 + j.val) = true

theorem RouteRow211OK : ∀ j : Fin 17, RouteRow211Check j :=
  Scan000325.checkRow (w := 17) RouteRow211 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow211Reversals j == 1)
    (211, 211 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction

/-- The flag-action routes for row index 215. -/
def RouteRow215 : Array (Route 2) := doubleRoutes% "1654:;1655:;1655:10;1655:0;1656:;1657:;1657:00\
    10;1657:10010;1658:;1659:;1660:;1660:0010;1660:10010"
/-- The recorded number of reversed routes for row 215. -/
def RouteRow215Reversals : ℕ := 12

/-- The route validity condition for a column of row 215. -/
abbrev RouteRow215Check (j : Fin 13) : Prop :=
  let route := (RouteRow215[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow215Reversals j.val == 1)
    (215, 215 + j.val) = true

theorem RouteRow215OK : ∀ j : Fin 13, RouteRow215Check j :=
  Scan000325.checkRow (w := 13) RouteRow215 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow215Reversals j == 1)
    (215, 215 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 219. -/
def RouteRow219 : Array (Route 2) := doubleRoutes% "1661:;1662:;1662:10;1662:0;1663:;1664:;1665:;1\
    665:0010;1665:10010"
/-- The recorded number of reversed routes for row 219. -/
def RouteRow219Reversals : ℕ := 12

/-- The route validity condition for a column of row 219. -/
abbrev RouteRow219Check (j : Fin 9) : Prop :=
  let route := (RouteRow219[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow219Reversals j.val == 1)
    (219, 219 + j.val) = true

theorem RouteRow219OK : ∀ j : Fin 9, RouteRow219Check j :=
  Scan000325.checkRow (w := 9) RouteRow219 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow219Reversals j == 1)
    (219, 219 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 223. -/
def RouteRow223 : Array (Route 2) := doubleRoutes% "1666:;1667:;1667:000;1667:00;1667:0"
/-- The recorded number of reversed routes for row 223. -/
def RouteRow223Reversals : ℕ := 0

/-- The route validity condition for a column of row 223. -/
abbrev RouteRow223Check (j : Fin 5) : Prop :=
  let route := (RouteRow223[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow223Reversals j.val == 1)
    (223, 223 + j.val) = true

theorem RouteRow223OK : ∀ j : Fin 5, RouteRow223Check j :=
  Scan000325.checkRow (w := 5) RouteRow223 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow223Reversals j == 1)
    (223, 223 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 224. -/
def RouteRow224 : Array (Route 2) := doubleRoutes% "1668:;1669:;1669:10;1669:0"
/-- The recorded number of reversed routes for row 224. -/
def RouteRow224Reversals : ℕ := 12

/-- The route validity condition for a column of row 224. -/
abbrev RouteRow224Check (j : Fin 4) : Prop :=
  let route := (RouteRow224[j.val]?).getD default
  numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow224Reversals j.val == 1)
    (224, 224 + j.val) = true

theorem RouteRow224OK : ∀ j : Fin 4, RouteRow224Check j :=
  Scan000325.checkRow (w := 4) RouteRow224 (fun j route =>
    numericPackedEitherRouteOK 228 8 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow224Reversals j == 1)
    (224, 224 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block300
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block300 -/
section
/- EN.Certificate.ReplayFlagActions.Block300.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block300



open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 228) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 228) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 0, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 228 := @Nat.sub_lt_sub_right j.val 228 0 h j.isLt
  let k : Fin 228 := ⟨j.val - 0, hj⟩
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
theorem RouteRow004Valid (j : Fin 228) (h : 4 ≤ j.val) :
    let route := (RouteRow004[j.val - 4]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 4, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 4 < 224 := @Nat.sub_lt_sub_right j.val 228 4 h j.isLt
  let k : Fin 224 := ⟨j.val - 4, hj⟩
  have he : 4 + (j.val - 4) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow004OK k
  unfold RouteRow004Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow004[j.val - 4]?.getD default)
    (packedImage 1 RouteRow004Reversals (j.val - 4) == 1)
    (blockIndex 4, j) (by
      simpa only [flagsSize, blockIndex_value 4 (by decide)] using hk)
theorem RouteRow005Valid (j : Fin 228) (h : 5 ≤ j.val) :
    let route := (RouteRow005[j.val - 5]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 5, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 5 < 223 := @Nat.sub_lt_sub_right j.val 228 5 h j.isLt
  let k : Fin 223 := ⟨j.val - 5, hj⟩
  have he : 5 + (j.val - 5) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow005OK k
  unfold RouteRow005Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow005[j.val - 5]?.getD default)
    (packedImage 1 RouteRow005Reversals (j.val - 5) == 1)
    (blockIndex 5, j) (by
      simpa only [flagsSize, blockIndex_value 5 (by decide)] using hk)
theorem RouteRow012Valid (j : Fin 228) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 12, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 216 := @Nat.sub_lt_sub_right j.val 228 12 h j.isLt
  let k : Fin 216 := ⟨j.val - 12, hj⟩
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
theorem RouteRow013Valid (j : Fin 228) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 13, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 215 := @Nat.sub_lt_sub_right j.val 228 13 h j.isLt
  let k : Fin 215 := ⟨j.val - 13, hj⟩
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
theorem RouteRow014Valid (j : Fin 228) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 14, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 214 := @Nat.sub_lt_sub_right j.val 228 14 h j.isLt
  let k : Fin 214 := ⟨j.val - 14, hj⟩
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
theorem RouteRow015Valid (j : Fin 228) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 15, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 213 := @Nat.sub_lt_sub_right j.val 228 15 h j.isLt
  let k : Fin 213 := ⟨j.val - 15, hj⟩
  have he : 15 + (j.val - 15) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow015OK k
  unfold RouteRow015Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow015[j.val - 15]?.getD default)
    (packedImage 1 RouteRow015Reversals (j.val - 15) == 1)
    (blockIndex 15, j) (by
      simpa only [flagsSize, blockIndex_value 15 (by decide)] using hk)
theorem RouteRow016Valid (j : Fin 228) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 16, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 212 := @Nat.sub_lt_sub_right j.val 228 16 h j.isLt
  let k : Fin 212 := ⟨j.val - 16, hj⟩
  have he : 16 + (j.val - 16) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow016OK k
  unfold RouteRow016Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow016[j.val - 16]?.getD default)
    (packedImage 1 RouteRow016Reversals (j.val - 16) == 1)
    (blockIndex 16, j) (by
      simpa only [flagsSize, blockIndex_value 16 (by decide)] using hk)
theorem RouteRow021Valid (j : Fin 228) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 21, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 207 := @Nat.sub_lt_sub_right j.val 228 21 h j.isLt
  let k : Fin 207 := ⟨j.val - 21, hj⟩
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
theorem RouteRow022Valid (j : Fin 228) (h : 22 ≤ j.val) :
    let route := (RouteRow022[j.val - 22]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 22, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 22 < 206 := @Nat.sub_lt_sub_right j.val 228 22 h j.isLt
  let k : Fin 206 := ⟨j.val - 22, hj⟩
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
theorem RouteRow023Valid (j : Fin 228) (h : 23 ≤ j.val) :
    let route := (RouteRow023[j.val - 23]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 23, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 23 < 205 := @Nat.sub_lt_sub_right j.val 228 23 h j.isLt
  let k : Fin 205 := ⟨j.val - 23, hj⟩
  have he : 23 + (j.val - 23) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow023OK k
  unfold RouteRow023Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow023[j.val - 23]?.getD default)
    (packedImage 1 RouteRow023Reversals (j.val - 23) == 1)
    (blockIndex 23, j) (by
      simpa only [flagsSize, blockIndex_value 23 (by decide)] using hk)
theorem RouteRow026Valid (j : Fin 228) (h : 26 ≤ j.val) :
    let route := (RouteRow026[j.val - 26]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 26, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 26 < 202 := @Nat.sub_lt_sub_right j.val 228 26 h j.isLt
  let k : Fin 202 := ⟨j.val - 26, hj⟩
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
theorem RouteRow027Valid (j : Fin 228) (h : 27 ≤ j.val) :
    let route := (RouteRow027[j.val - 27]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 27, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 27 < 201 := @Nat.sub_lt_sub_right j.val 228 27 h j.isLt
  let k : Fin 201 := ⟨j.val - 27, hj⟩
  have he : 27 + (j.val - 27) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow027OK k
  unfold RouteRow027Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow027[j.val - 27]?.getD default)
    (packedImage 1 RouteRow027Reversals (j.val - 27) == 1)
    (blockIndex 27, j) (by
      simpa only [flagsSize, blockIndex_value 27 (by decide)] using hk)
theorem RouteRow043Valid (j : Fin 228) (h : 43 ≤ j.val) :
    let route := (RouteRow043[j.val - 43]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 43, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 43 < 185 := @Nat.sub_lt_sub_right j.val 228 43 h j.isLt
  let k : Fin 185 := ⟨j.val - 43, hj⟩
  have he : 43 + (j.val - 43) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow043OK k
  unfold RouteRow043Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow043[j.val - 43]?.getD default)
    (packedImage 1 RouteRow043Reversals (j.val - 43) == 1)
    (blockIndex 43, j) (by
      simpa only [flagsSize, blockIndex_value 43 (by decide)] using hk)
theorem RouteRow045Valid (j : Fin 228) (h : 45 ≤ j.val) :
    let route := (RouteRow045[j.val - 45]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 45, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 45 < 183 := @Nat.sub_lt_sub_right j.val 228 45 h j.isLt
  let k : Fin 183 := ⟨j.val - 45, hj⟩
  have he : 45 + (j.val - 45) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow045OK k
  unfold RouteRow045Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow045[j.val - 45]?.getD default)
    (packedImage 1 RouteRow045Reversals (j.val - 45) == 1)
    (blockIndex 45, j) (by
      simpa only [flagsSize, blockIndex_value 45 (by decide)] using hk)
theorem RouteRow047Valid (j : Fin 228) (h : 47 ≤ j.val) :
    let route := (RouteRow047[j.val - 47]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 47, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 47 < 181 := @Nat.sub_lt_sub_right j.val 228 47 h j.isLt
  let k : Fin 181 := ⟨j.val - 47, hj⟩
  have he : 47 + (j.val - 47) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow047OK k
  unfold RouteRow047Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow047[j.val - 47]?.getD default)
    (packedImage 1 RouteRow047Reversals (j.val - 47) == 1)
    (blockIndex 47, j) (by
      simpa only [flagsSize, blockIndex_value 47 (by decide)] using hk)
theorem RouteRow049Valid (j : Fin 228) (h : 49 ≤ j.val) :
    let route := (RouteRow049[j.val - 49]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 49, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 49 < 179 := @Nat.sub_lt_sub_right j.val 228 49 h j.isLt
  let k : Fin 179 := ⟨j.val - 49, hj⟩
  have he : 49 + (j.val - 49) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow049OK k
  unfold RouteRow049Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow049[j.val - 49]?.getD default)
    (packedImage 1 RouteRow049Reversals (j.val - 49) == 1)
    (blockIndex 49, j) (by
      simpa only [flagsSize, blockIndex_value 49 (by decide)] using hk)
theorem RouteRow051Valid (j : Fin 228) (h : 51 ≤ j.val) :
    let route := (RouteRow051[j.val - 51]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 51, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 51 < 177 := @Nat.sub_lt_sub_right j.val 228 51 h j.isLt
  let k : Fin 177 := ⟨j.val - 51, hj⟩
  have he : 51 + (j.val - 51) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow051OK k
  unfold RouteRow051Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow051[j.val - 51]?.getD default)
    (packedImage 1 RouteRow051Reversals (j.val - 51) == 1)
    (blockIndex 51, j) (by
      simpa only [flagsSize, blockIndex_value 51 (by decide)] using hk)
theorem RouteRow053Valid (j : Fin 228) (h : 53 ≤ j.val) :
    let route := (RouteRow053[j.val - 53]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 53, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 53 < 175 := @Nat.sub_lt_sub_right j.val 228 53 h j.isLt
  let k : Fin 175 := ⟨j.val - 53, hj⟩
  have he : 53 + (j.val - 53) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow053OK k
  unfold RouteRow053Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow053[j.val - 53]?.getD default)
    (packedImage 1 RouteRow053Reversals (j.val - 53) == 1)
    (blockIndex 53, j) (by
      simpa only [flagsSize, blockIndex_value 53 (by decide)] using hk)
theorem RouteRow054Valid (j : Fin 228) (h : 54 ≤ j.val) :
    let route := (RouteRow054[j.val - 54]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 54, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 54 < 174 := @Nat.sub_lt_sub_right j.val 228 54 h j.isLt
  let k : Fin 174 := ⟨j.val - 54, hj⟩
  have he : 54 + (j.val - 54) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow054OK k
  unfold RouteRow054Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow054[j.val - 54]?.getD default)
    (packedImage 1 RouteRow054Reversals (j.val - 54) == 1)
    (blockIndex 54, j) (by
      simpa only [flagsSize, blockIndex_value 54 (by decide)] using hk)
theorem RouteRow097Valid (j : Fin 228) (h : 97 ≤ j.val) :
    let route := (RouteRow097[j.val - 97]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 97, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 97 < 131 := @Nat.sub_lt_sub_right j.val 228 97 h j.isLt
  let k : Fin 131 := ⟨j.val - 97, hj⟩
  have he : 97 + (j.val - 97) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow097OK k
  unfold RouteRow097Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow097[j.val - 97]?.getD default)
    (packedImage 1 RouteRow097Reversals (j.val - 97) == 1)
    (blockIndex 97, j) (by
      simpa only [flagsSize, blockIndex_value 97 (by decide)] using hk)
theorem RouteRow100Valid (j : Fin 228) (h : 100 ≤ j.val) :
    let route := (RouteRow100[j.val - 100]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 100, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 100 < 128 := @Nat.sub_lt_sub_right j.val 228 100 h j.isLt
  let k : Fin 128 := ⟨j.val - 100, hj⟩
  have he : 100 + (j.val - 100) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow100OK k
  unfold RouteRow100Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow100[j.val - 100]?.getD default)
    (packedImage 1 RouteRow100Reversals (j.val - 100) == 1)
    (blockIndex 100, j) (by
      simpa only [flagsSize, blockIndex_value 100 (by decide)] using hk)
theorem RouteRow101Valid (j : Fin 228) (h : 101 ≤ j.val) :
    let route := (RouteRow101[j.val - 101]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 101, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 101 < 127 := @Nat.sub_lt_sub_right j.val 228 101 h j.isLt
  let k : Fin 127 := ⟨j.val - 101, hj⟩
  have he : 101 + (j.val - 101) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow101OK k
  unfold RouteRow101Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow101[j.val - 101]?.getD default)
    (packedImage 1 RouteRow101Reversals (j.val - 101) == 1)
    (blockIndex 101, j) (by
      simpa only [flagsSize, blockIndex_value 101 (by decide)] using hk)
theorem RouteRow104Valid (j : Fin 228) (h : 104 ≤ j.val) :
    let route := (RouteRow104[j.val - 104]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 104, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 104 < 124 := @Nat.sub_lt_sub_right j.val 228 104 h j.isLt
  let k : Fin 124 := ⟨j.val - 104, hj⟩
  have he : 104 + (j.val - 104) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow104OK k
  unfold RouteRow104Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow104[j.val - 104]?.getD default)
    (packedImage 1 RouteRow104Reversals (j.val - 104) == 1)
    (blockIndex 104, j) (by
      simpa only [flagsSize, blockIndex_value 104 (by decide)] using hk)
theorem RouteRow107Valid (j : Fin 228) (h : 107 ≤ j.val) :
    let route := (RouteRow107[j.val - 107]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 107, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 107 < 121 := @Nat.sub_lt_sub_right j.val 228 107 h j.isLt
  let k : Fin 121 := ⟨j.val - 107, hj⟩
  have he : 107 + (j.val - 107) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow107OK k
  unfold RouteRow107Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow107[j.val - 107]?.getD default)
    (packedImage 1 RouteRow107Reversals (j.val - 107) == 1)
    (blockIndex 107, j) (by
      simpa only [flagsSize, blockIndex_value 107 (by decide)] using hk)
theorem RouteRow108Valid (j : Fin 228) (h : 108 ≤ j.val) :
    let route := (RouteRow108[j.val - 108]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 108, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 108 < 120 := @Nat.sub_lt_sub_right j.val 228 108 h j.isLt
  let k : Fin 120 := ⟨j.val - 108, hj⟩
  have he : 108 + (j.val - 108) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow108OK k
  unfold RouteRow108Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow108[j.val - 108]?.getD default)
    (packedImage 1 RouteRow108Reversals (j.val - 108) == 1)
    (blockIndex 108, j) (by
      simpa only [flagsSize, blockIndex_value 108 (by decide)] using hk)
theorem RouteRow109Valid (j : Fin 228) (h : 109 ≤ j.val) :
    let route := (RouteRow109[j.val - 109]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 109, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 109 < 119 := @Nat.sub_lt_sub_right j.val 228 109 h j.isLt
  let k : Fin 119 := ⟨j.val - 109, hj⟩
  have he : 109 + (j.val - 109) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow109OK k
  unfold RouteRow109Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow109[j.val - 109]?.getD default)
    (packedImage 1 RouteRow109Reversals (j.val - 109) == 1)
    (blockIndex 109, j) (by
      simpa only [flagsSize, blockIndex_value 109 (by decide)] using hk)
theorem RouteRow211Valid (j : Fin 228) (h : 211 ≤ j.val) :
    let route := (RouteRow211[j.val - 211]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 211, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 211 < 17 := @Nat.sub_lt_sub_right j.val 228 211 h j.isLt
  let k : Fin 17 := ⟨j.val - 211, hj⟩
  have he : 211 + (j.val - 211) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow211OK k
  unfold RouteRow211Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow211[j.val - 211]?.getD default)
    (packedImage 1 RouteRow211Reversals (j.val - 211) == 1)
    (blockIndex 211, j) (by
      simpa only [flagsSize, blockIndex_value 211 (by decide)] using hk)
theorem RouteRow215Valid (j : Fin 228) (h : 215 ≤ j.val) :
    let route := (RouteRow215[j.val - 215]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 215, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 215 < 13 := @Nat.sub_lt_sub_right j.val 228 215 h j.isLt
  let k : Fin 13 := ⟨j.val - 215, hj⟩
  have he : 215 + (j.val - 215) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow215OK k
  unfold RouteRow215Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow215[j.val - 215]?.getD default)
    (packedImage 1 RouteRow215Reversals (j.val - 215) == 1)
    (blockIndex 215, j) (by
      simpa only [flagsSize, blockIndex_value 215 (by decide)] using hk)
theorem RouteRow219Valid (j : Fin 228) (h : 219 ≤ j.val) :
    let route := (RouteRow219[j.val - 219]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 219, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 219 < 9 := @Nat.sub_lt_sub_right j.val 228 219 h j.isLt
  let k : Fin 9 := ⟨j.val - 219, hj⟩
  have he : 219 + (j.val - 219) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow219OK k
  unfold RouteRow219Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow219[j.val - 219]?.getD default)
    (packedImage 1 RouteRow219Reversals (j.val - 219) == 1)
    (blockIndex 219, j) (by
      simpa only [flagsSize, blockIndex_value 219 (by decide)] using hk)
theorem RouteRow223Valid (j : Fin 228) (h : 223 ≤ j.val) :
    let route := (RouteRow223[j.val - 223]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 223, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 223 < 5 := @Nat.sub_lt_sub_right j.val 228 223 h j.isLt
  let k : Fin 5 := ⟨j.val - 223, hj⟩
  have he : 223 + (j.val - 223) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow223OK k
  unfold RouteRow223Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow223[j.val - 223]?.getD default)
    (packedImage 1 RouteRow223Reversals (j.val - 223) == 1)
    (blockIndex 223, j) (by
      simpa only [flagsSize, blockIndex_value 223 (by decide)] using hk)
theorem RouteRow224Valid (j : Fin 228) (h : 224 ≤ j.val) :
    let route := (RouteRow224[j.val - 224]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 224, j) (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 224 < 4 := @Nat.sub_lt_sub_right j.val 228 224 h j.isLt
  let k : Fin 4 := ⟨j.val - 224, hj⟩
  have he : 224 + (j.val - 224) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow224OK k
  unfold RouteRow224Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 8 packedImages
    packedImages_eq 32 representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow224[j.val - 224]?.getD default)
    (packedImage 1 RouteRow224Reversals (j.val - 224) == 1)
    (blockIndex 224, j) (by
      simpa only [flagsSize, blockIndex_value 224 (by decide)] using hk)

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 228) : Fin 32 × List (Fin 2) :=
  (if i.val < 114 then (if i.val < 57 then (if i.val < 28 then (if i.val < 14 then (if i.val < 7
    then (if i.val < 3 then (if i.val < 1 then (0, []) else (if i.val < 2 then (0, [0, 0, 0])
    else (0, [0, 0]))) else (if i.val < 5 then (if i.val < 4 then (0, [0]) else (1, [])) else
    (if i.val < 6 then (2, []) else (1, [0, 0, 0])))) else (if i.val < 10 then (if i.val < 8
    then (2, [0, 0, 0]) else (if i.val < 9 then (1, [0, 0]) else (2, [0, 0]))) else (if i.val <
    12 then (if i.val < 11 then (1, [0]) else (2, [0])) else (if i.val < 13 then (3, []) else
    (4, []))))) else (if i.val < 21 then (if i.val < 17 then (if i.val < 15 then (5, []) else
    (if i.val < 16 then (6, []) else (7, []))) else (if i.val < 19 then (if i.val < 18 then (6,
    [0, 0, 1, 0]) else (7, [0, 0, 1, 0])) else (if i.val < 20 then (6, [1, 0, 0, 1, 0]) else (7,
    [1, 0, 0, 1, 0])))) else (if i.val < 24 then (if i.val < 22 then (8, []) else (if i.val < 23
    then (9, []) else (10, []))) else (if i.val < 26 then (if i.val < 25 then (10, [0, 0, 1, 0])
    else (10, [1, 0, 0, 1, 0])) else (if i.val < 27 then (11, []) else (12, [])))))) else (if
    i.val < 42 then (if i.val < 35 then (if i.val < 31 then (if i.val < 29 then (6, [0, 0, 1, 0,
    0]) else (if i.val < 30 then (7, [0, 0, 1, 0, 0]) else (4, [0, 0, 0]))) else (if i.val < 33
    then (if i.val < 32 then (5, [0, 0, 0]) else (6, [0, 0, 0])) else (if i.val < 34 then (7, [
    0, 0, 0]) else (6, [0, 1, 0])))) else (if i.val < 38 then (if i.val < 36 then (7, [0, 1, 0])
    else (if i.val < 37 then (8, [0, 0, 0]) else (10, [0, 0, 1, 0, 0]))) else (if i.val < 40
    then (if i.val < 39 then (9, [0, 0, 0]) else (10, [0, 0, 0])) else (if i.val < 41 then (10,
    [0, 1, 0]) else (11, [0, 0, 0]))))) else (if i.val < 49 then (if i.val < 45 then (if i.val <
    43 then (12, [0, 0, 0]) else (if i.val < 44 then (13, []) else (13, [0, 0, 1, 0, 0]))) else
    (if i.val < 47 then (if i.val < 46 then (14, []) else (14, [1])) else (if i.val < 48 then
    (15, []) else (15, [0, 0, 1, 0, 0])))) else (if i.val < 53 then (if i.val < 51 then (if
    i.val < 50 then (16, []) else (16, [0, 0, 1, 0, 0])) else (if i.val < 52 then (17, []) else
    (17, [1]))) else (if i.val < 55 then (if i.val < 54 then (18, []) else (19, [])) else (if
    i.val < 56 then (19, [0, 0, 1, 0, 0]) else (6, [1, 0]))))))) else (if i.val < 85 then (if
    i.val < 71 then (if i.val < 64 then (if i.val < 60 then (if i.val < 58 then (7, [1, 0]) else
    (if i.val < 59 then (6, [0, 1, 0, 0]) else (7, [0, 1, 0, 0]))) else (if i.val < 62 then (if
    i.val < 61 then (4, [0, 0]) else (5, [0, 0])) else (if i.val < 63 then (6, [0, 0]) else (7,
    [0, 0])))) else (if i.val < 67 then (if i.val < 65 then (8, [0, 0]) else (if i.val < 66 then
    (10, [1, 0]) else (10, [0, 1, 0, 0]))) else (if i.val < 69 then (if i.val < 68 then (9, [0,
    0]) else (10, [0, 0])) else (if i.val < 70 then (11, [0, 0]) else (12, [0, 0]))))) else (if
    i.val < 78 then (if i.val < 74 then (if i.val < 72 then (13, [0, 0, 1, 0]) else (if i.val <
    73 then (14, [1, 0]) else (13, [1, 0]))) else (if i.val < 76 then (if i.val < 75 then (14, [
    1, 0, 1]) else (15, [0, 0, 1, 0])) else (if i.val < 77 then (15, [1, 0]) else (16, [0, 0, 1,
    0])))) else (if i.val < 81 then (if i.val < 79 then (17, [1, 0]) else (if i.val < 80 then
    (16, [1, 0]) else (17, [1, 0, 1]))) else (if i.val < 83 then (if i.val < 82 then (18, [1, 0
    ]) else (19, [0, 0, 1, 0])) else (if i.val < 84 then (19, [1, 0]) else (14, [1, 0, 1, 0
    ])))))) else (if i.val < 99 then (if i.val < 92 then (if i.val < 88 then (if i.val < 86 then
    (13, [0, 0, 0]) else (if i.val < 87 then (13, [0, 1, 0, 0]) else (14, [0, 0, 0]))) else (if
    i.val < 90 then (if i.val < 89 then (15, [0, 0, 0]) else (15, [0, 1, 0, 0])) else (if i.val
    < 91 then (17, [1, 0, 1, 0]) else (16, [0, 0, 0])))) else (if i.val < 95 then (if i.val < 93
    then (16, [0, 1, 0, 0]) else (if i.val < 94 then (17, [0, 0, 0]) else (18, [0, 0, 0]))) else
    (if i.val < 97 then (if i.val < 96 then (19, [0, 0, 0]) else (19, [0, 1, 0, 0])) else (if
    i.val < 98 then (20, []) else (20, [1, 0, 1, 0]))))) else (if i.val < 106 then (if i.val <
    102 then (if i.val < 100 then (20, [1, 0]) else (if i.val < 101 then (21, []) else (22, [
    ]))) else (if i.val < 104 then (if i.val < 103 then (22, [1, 0, 1, 0]) else (22, [1, 0]))
    else (if i.val < 105 then (23, []) else (23, [1, 0, 1, 0])))) else (if i.val < 110 then (if
    i.val < 108 then (if i.val < 107 then (23, [1, 0]) else (24, [])) else (if i.val < 109 then
    (25, []) else (26, []))) else (if i.val < 112 then (if i.val < 111 then (26, [1, 0, 1, 0])
    else (26, [1, 0])) else (if i.val < 113 then (6, [0]) else (7, [0])))))))) else (if i.val <
    171 then (if i.val < 142 then (if i.val < 128 then (if i.val < 121 then (if i.val < 117 then
    (if i.val < 115 then (6, [1, 0, 1, 0, 0]) else (if i.val < 116 then (7, [1, 0, 1, 0, 0])
    else (6, [1, 0, 0]))) else (if i.val < 119 then (if i.val < 118 then (7, [1, 0, 0]) else (4,
    [0])) else (if i.val < 120 then (5, [0]) else (8, [0])))) else (if i.val < 124 then (if
    i.val < 122 then (10, [0]) else (if i.val < 123 then (10, [1, 0, 1, 0, 0]) else (10, [1, 0,
    0]))) else (if i.val < 126 then (if i.val < 125 then (9, [0]) else (11, [0])) else (if i.val
    < 127 then (12, [0]) else (13, [1, 0, 0, 1, 0]))))) else (if i.val < 135 then (if i.val <
    131 then (if i.val < 129 then (14, [0]) else (if i.val < 130 then (14, [0, 1]) else (13, [0
    ]))) else (if i.val < 133 then (if i.val < 132 then (15, [1, 0, 0, 1, 0]) else (15, [0]))
    else (if i.val < 134 then (16, [1, 0, 0, 1, 0]) else (17, [0])))) else (if i.val < 138 then
    (if i.val < 136 then (17, [0, 1]) else (if i.val < 137 then (16, [0]) else (18, [0]))) else
    (if i.val < 140 then (if i.val < 139 then (19, [1, 0, 0, 1, 0]) else (19, [0])) else (if
    i.val < 141 then (14, [0, 1, 0]) else (13, [0, 1, 0])))))) else (if i.val < 156 then (if
    i.val < 149 then (if i.val < 145 then (if i.val < 143 then (14, [1, 0, 0, 0]) else (if i.val
    < 144 then (13, [1, 0, 1, 0, 0]) else (15, [0, 1, 0]))) else (if i.val < 147 then (if i.val
    < 146 then (15, [1, 0, 1, 0, 0]) else (17, [0, 1, 0])) else (if i.val < 148 then (16, [0, 1,
    0]) else (17, [1, 0, 0, 0])))) else (if i.val < 152 then (if i.val < 150 then (16, [1, 0, 1,
    0, 0]) else (if i.val < 151 then (18, [0, 1, 0]) else (19, [0, 1, 0]))) else (if i.val < 154
    then (if i.val < 153 then (19, [1, 0, 1, 0, 0]) else (20, [1])) else (if i.val < 155 then
    (20, [0, 1, 0]) else (21, [0]))))) else (if i.val < 163 then (if i.val < 159 then (if i.val
    < 157 then (20, [0]) else (if i.val < 158 then (22, [1]) else (22, [0, 1, 0]))) else (if
    i.val < 161 then (if i.val < 160 then (22, [0]) else (23, [1])) else (if i.val < 162 then
    (23, [0, 1, 0]) else (24, [0])))) else (if i.val < 167 then (if i.val < 165 then (if i.val <
    164 then (23, [0]) else (25, [0])) else (if i.val < 166 then (26, [1]) else (26, [0, 1, 0
    ]))) else (if i.val < 169 then (if i.val < 168 then (26, [0]) else (14, [0, 0])) else (if
    i.val < 170 then (14, [0, 0, 1]) else (13, [0, 0]))))))) else (if i.val < 199 then (if i.val
    < 185 then (if i.val < 178 then (if i.val < 174 then (if i.val < 172 then (13, [1, 0, 0])
    else (if i.val < 173 then (15, [0, 0]) else (15, [1, 0, 0]))) else (if i.val < 176 then (if
    i.val < 175 then (17, [0, 0]) else (17, [0, 0, 1])) else (if i.val < 177 then (16, [0, 0])
    else (16, [1, 0, 0])))) else (if i.val < 181 then (if i.val < 179 then (18, [0, 0]) else (if
    i.val < 180 then (19, [0, 0]) else (19, [1, 0, 0]))) else (if i.val < 183 then (if i.val <
    182 then (20, [0, 0, 1, 0]) else (21, [0, 0])) else (if i.val < 184 then (20, [0, 0]) else
    (20, [0, 1]))))) else (if i.val < 192 then (if i.val < 188 then (if i.val < 186 then (22, [
    0, 0, 1, 0]) else (if i.val < 187 then (22, [0, 0]) else (22, [0, 1]))) else (if i.val < 190
    then (if i.val < 189 then (23, [0, 0, 1, 0]) else (24, [0, 0])) else (if i.val < 191 then
    (23, [0, 0]) else (23, [0, 1])))) else (if i.val < 195 then (if i.val < 193 then (25, [0, 0
    ]) else (if i.val < 194 then (26, [0, 0, 1, 0]) else (26, [0, 0]))) else (if i.val < 197
    then (if i.val < 196 then (26, [0, 1]) else (21, [0, 0, 0])) else (if i.val < 198 then (20,
    [0, 0, 0]) else (20, [0, 0, 1])))))) else (if i.val < 213 then (if i.val < 206 then (if
    i.val < 202 then (if i.val < 200 then (20, [1, 0, 0, 1]) else (if i.val < 201 then (22, [0,
    0, 0]) else (22, [0, 0, 1]))) else (if i.val < 204 then (if i.val < 203 then (22, [1, 0, 0,
    1]) else (24, [0, 0, 0])) else (if i.val < 205 then (23, [0, 0, 0]) else (23, [0, 0, 1]))))
    else (if i.val < 209 then (if i.val < 207 then (23, [1, 0, 0, 1]) else (if i.val < 208 then
    (25, [0, 0, 0]) else (26, [0, 0, 0]))) else (if i.val < 211 then (if i.val < 210 then (26, [
    0, 0, 1]) else (26, [1, 0, 0, 1])) else (if i.val < 212 then (27, []) else (27, [0, 0, 0
    ]))))) else (if i.val < 220 then (if i.val < 216 then (if i.val < 214 then (27, [0, 0]) else
    (if i.val < 215 then (27, [0]) else (28, []))) else (if i.val < 218 then (if i.val < 217
    then (28, [0, 0, 0]) else (28, [0, 0])) else (if i.val < 219 then (28, [0]) else (29, []))))
    else (if i.val < 224 then (if i.val < 222 then (if i.val < 221 then (29, [0, 0, 0]) else
    (29, [0, 0])) else (if i.val < 223 then (29, [0]) else (30, []))) else (if i.val < 226 then
    (if i.val < 225 then (31, []) else (31, [0, 0, 0])) else (if i.val < 227 then (31, [0, 0])
    else (31, [0])))))))))

/-- The base flag positions from which row routes begin. -/
def bases (i : Fin 32) : Fin 228 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1
    then blockIndex 0 else blockIndex 4) else (if i.val < 3 then blockIndex 5 else blockIndex
    12)) else (if i.val < 6 then (if i.val < 5 then blockIndex 13 else blockIndex 14) else (if
    i.val < 7 then blockIndex 15 else blockIndex 16))) else (if i.val < 12 then (if i.val < 10
    then (if i.val < 9 then blockIndex 21 else blockIndex 22) else (if i.val < 11 then
    blockIndex 23 else blockIndex 26)) else (if i.val < 14 then (if i.val < 13 then blockIndex
    27 else blockIndex 43) else (if i.val < 15 then blockIndex 45 else blockIndex 47)))) else
    (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then blockIndex
    49 else blockIndex 51) else (if i.val < 19 then blockIndex 53 else blockIndex 54)) else (if
    i.val < 22 then (if i.val < 21 then blockIndex 97 else blockIndex 100) else (if i.val < 23
    then blockIndex 101 else blockIndex 104))) else (if i.val < 28 then (if i.val < 26 then (if
    i.val < 25 then blockIndex 107 else blockIndex 108) else (if i.val < 27 then blockIndex 109
    else blockIndex 211)) else (if i.val < 30 then (if i.val < 29 then blockIndex 215 else
    blockIndex 219) else (if i.val < 31 then blockIndex 223 else blockIndex 224)))))

/-- The base flag position of the selected flag's row route. -/
def firstBase (i : Fin 228) : Fin 228 := bases (firstRoute i).1

/-- The validity condition for the selected row route's first flag. -/
abbrev firstClassCheck (i : Fin 228) : Prop :=
  (run actions (firstRoute i).2 (i, i)).1.val = (firstBase i).val ∧ firstBase i ≤ i ∧
    ∀ g, firstBase (replayFinImage (actions g).images i) = firstBase i

theorem firstClassPart0 : ∀ i : Fin (indexSliceWidth 228 (0 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (0 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart1 : ∀ i : Fin (indexSliceWidth 228 (1 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (1 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart2 : ∀ i : Fin (indexSliceWidth 228 (2 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (2 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart3 : ∀ i : Fin (indexSliceWidth 228 (3 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (3 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart4 : ∀ i : Fin (indexSliceWidth 228 (4 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (4 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart5 : ∀ i : Fin (indexSliceWidth 228 (5 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (5 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart6 : ∀ i : Fin (indexSliceWidth 228 (6 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (6 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart7 : ∀ i : Fin (indexSliceWidth 228 (7 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (7 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart8 : ∀ i : Fin (indexSliceWidth 228 (8 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (8 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart9 : ∀ i : Fin (indexSliceWidth 228 (9 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (9 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart10 : ∀ i : Fin (indexSliceWidth 228 (10 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (10 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart11 : ∀ i : Fin (indexSliceWidth 228 (11 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (11 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart12 : ∀ i : Fin (indexSliceWidth 228 (12 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (12 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart13 : ∀ i : Fin (indexSliceWidth 228 (13 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (13 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart14 : ∀ i : Fin (indexSliceWidth 228 (14 : Fin ((228 + 15) / 16))),
    firstClassCheck (indexFromSlice (14 : Fin ((228 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel

theorem firstClassAll : ∀ i : Fin 228, firstClassCheck i := by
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
  · exact firstClassPart10
  · exact firstClassPart11
  · exact firstClassPart12
  · exact firstClassPart13
  · exact firstClassPart14

/-- The cell routes for the selected base flag positions. -/
def routeRows (i : Fin 32) : Array (Route 2) :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1
    then RouteRow000 else RouteRow004) else (if i.val < 3 then RouteRow005 else RouteRow012))
    else (if i.val < 6 then (if i.val < 5 then RouteRow013 else RouteRow014) else (if i.val < 7
    then RouteRow015 else RouteRow016))) else (if i.val < 12 then (if i.val < 10 then (if i.val
    < 9 then RouteRow021 else RouteRow022) else (if i.val < 11 then RouteRow023 else
    RouteRow026)) else (if i.val < 14 then (if i.val < 13 then RouteRow027 else RouteRow043)
    else (if i.val < 15 then RouteRow045 else RouteRow047)))) else (if i.val < 24 then (if i.val
    < 20 then (if i.val < 18 then (if i.val < 17 then RouteRow049 else RouteRow051) else (if
    i.val < 19 then RouteRow053 else RouteRow054)) else (if i.val < 22 then (if i.val < 21 then
    RouteRow097 else RouteRow100) else (if i.val < 23 then RouteRow101 else RouteRow104))) else
    (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then RouteRow107 else RouteRow108)
    else (if i.val < 27 then RouteRow109 else RouteRow211)) else (if i.val < 30 then (if i.val <
    29 then RouteRow215 else RouteRow219) else (if i.val < 31 then RouteRow223 else
    RouteRow224)))))

/-- Read the route to a representative from a base row and column. -/
def rowRoute (a : Fin 32) (j : Fin 228) : Route 2 :=
  ((routeRows a)[j.val - (bases a).val]?).getD default

private theorem rowAt (a : Fin 32) (j : Fin 228)
    (index : ℕ) (row : Array (Route 2)) (h : bases a ≤ j)
    (valid : index ≤ j.val → gluingEither (present := flagsPresent) (blockIndex index, j)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (row[j.val - index]?.getD default)).keys) (bound : index < 228)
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

theorem rowKeys_eq (a : Fin 32) (j : Fin 228) (h : bases a ≤ j) :
    gluingEither (present := flagsPresent) (bases a, j)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  fin_cases a
  · exact rowAt _ _ 0 _ h (RouteRow000Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 4 _ h (RouteRow004Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 5 _ h (RouteRow005Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 12 _ h (RouteRow012Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 13 _ h (RouteRow013Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 14 _ h (RouteRow014Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 15 _ h (RouteRow015Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 16 _ h (RouteRow016Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 21 _ h (RouteRow021Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 22 _ h (RouteRow022Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 23 _ h (RouteRow023Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 26 _ h (RouteRow026Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 27 _ h (RouteRow027Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 43 _ h (RouteRow043Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 45 _ h (RouteRow045Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 47 _ h (RouteRow047Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 49 _ h (RouteRow049Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 51 _ h (RouteRow051Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 53 _ h (RouteRow053Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 54 _ h (RouteRow054Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 97 _ h (RouteRow097Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 100 _ h (RouteRow100Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 101 _ h (RouteRow101Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 104 _ h (RouteRow104Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 107 _ h (RouteRow107Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 108 _ h (RouteRow108Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 109 _ h (RouteRow109Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 211 _ h (RouteRow211Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 215 _ h (RouteRow215Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 219 _ h (RouteRow219Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 223 _ h (RouteRow223Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 224 _ h (RouteRow224Valid j) (by decide) (by checked_rfl) (by checked_rfl)

/-- Apply the first row route's actions to the specified column position. -/
def firstColumn (i j : Fin 228) : Fin 228 := (run actions (firstRoute i).2 (j, j)).2


/-- Evaluate the same action on a column using its already verified packed images. -/
def fastColumn (i j : Fin 228) : Fin 228 :=
  ⟨(runPacked 228 8 packedImages (firstRoute i).2 (j.val, j.val)).2 % 228,
    Nat.mod_lt _ (by decide)⟩

theorem fastColumn_eq (i j : Fin 228) : fastColumn i j = firstColumn i j := by
  have h := (runPacked_eq packedImages imageTable packedImages_eq (firstRoute i).2 j j).trans
    (runNat_eq actions imageTable imageTable_eq (firstRoute i).2 (j, j))
  apply Fin.ext
  change (runPacked 228 8 packedImages (firstRoute i).2 (j.val, j.val)).2 % 228 = _
  rw [h]
  exact Nat.mod_eq_of_lt (firstColumn i j).isLt

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 228) : Route 2 :=
  if firstBase i ≤ firstBase j then rowRoute (firstRoute i).1 (fastColumn i j)
  else rowRoute (firstRoute j).1 (fastColumn j i)

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 228) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)).keys

theorem firstCell_keys (i j : Fin 228) (h : firstBase i ≤ firstBase j) :
    gluingEither (present := flagsPresent) (i, j)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (rowRoute (firstRoute i).1 (firstColumn i j))).keys := by
  have hs := run_preserves_class actions firstBase (fun g i => (firstClassAll i).2.2 g)
    (firstRoute i).2 j
  have hleader : firstBase i ≤ firstBase (firstColumn i j) := hs ▸ h
  have heligible := hleader.trans (firstClassAll (firstColumn i j)).2.1
  exact gluingEither_of_cell actions (firstRoute i).2 i j _ (Fin.ext (firstClassAll i).1) _
    (rowKeys_eq _ _ heligible)

theorem keys_eq (i j : Fin 228) (_h : i ≤ j) :
    gluingEither (present := flagsPresent) (i, j) (keys i j) := by
  by_cases h : firstBase i ≤ firstBase j
  · simpa only [keys, routeAt, fastColumn_eq, ite_eq_left h] using firstCell_keys i j h
  · have hs := firstCell_keys j i (le_of_not_ge h)
    simpa only [keys, routeAt, fastColumn_eq, ite_eq_right h] using (gluingEither_swap _ _ _).mpr hs

end EN.Certificate.ReplayFlagActions.Block300
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block300 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block300



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block300.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block300.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block300.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block300.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block300.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block300.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_either H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block300.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block300.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block300.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block300
end
end
end
