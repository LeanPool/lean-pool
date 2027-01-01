/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337.PageCoordinates.CoordinateArrays
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock337.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock337.B0065
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock337.B0069
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock337.B0073
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check coordinate pages 256 through 319 of block 337. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block337

open EN.Certificate.ReplayGluingRows.Block337 VerifiedFlagAction

/-- The data at page 8192 of the chunked certificate array. -/
def page8192 : RepresentativePage block root flagsPresent where
  representatives := Representatives8192.representativesPart
  coordinates := points8192
  checked := coordinatesOfList Representatives8192.representativesPart points8192 (by checked_rfl)
/-- The data at page 8224 of the chunked certificate array. -/
def page8224 : RepresentativePage block root flagsPresent where
  representatives := Representatives8224.representativesPart
  coordinates := points8224
  checked := coordinatesOfList Representatives8224.representativesPart points8224 (by checked_rfl)
/-- The data at page 8256 of the chunked certificate array. -/
def page8256 : RepresentativePage block root flagsPresent where
  representatives := Representatives8256.representativesPart
  coordinates := points8256
  checked := coordinatesOfList Representatives8256.representativesPart points8256 (by checked_rfl)
/-- The data at page 8288 of the chunked certificate array. -/
def page8288 : RepresentativePage block root flagsPresent where
  representatives := Representatives8288.representativesPart
  coordinates := points8288
  checked := coordinatesOfList Representatives8288.representativesPart points8288 (by checked_rfl)
/-- The data at page 8320 of the chunked certificate array. -/
def page8320 : RepresentativePage block root flagsPresent where
  representatives := Representatives8320.representativesPart
  coordinates := points8320
  checked := coordinatesOfList Representatives8320.representativesPart points8320 (by checked_rfl)
/-- The data at page 8352 of the chunked certificate array. -/
def page8352 : RepresentativePage block root flagsPresent where
  representatives := Representatives8352.representativesPart
  coordinates := points8352
  checked := coordinatesOfList Representatives8352.representativesPart points8352 (by checked_rfl)
/-- The data at page 8384 of the chunked certificate array. -/
def page8384 : RepresentativePage block root flagsPresent where
  representatives := Representatives8384.representativesPart
  coordinates := points8384
  checked := coordinatesOfList Representatives8384.representativesPart points8384 (by checked_rfl)
/-- The data at page 8416 of the chunked certificate array. -/
def page8416 : RepresentativePage block root flagsPresent where
  representatives := Representatives8416.representativesPart
  coordinates := points8416
  checked := coordinatesOfList Representatives8416.representativesPart points8416 (by checked_rfl)
/-- The data at page 8448 of the chunked certificate array. -/
def page8448 : RepresentativePage block root flagsPresent where
  representatives := Representatives8448.representativesPart
  coordinates := points8448
  checked := coordinatesOfList Representatives8448.representativesPart points8448 (by checked_rfl)
/-- The data at page 8480 of the chunked certificate array. -/
def page8480 : RepresentativePage block root flagsPresent where
  representatives := Representatives8480.representativesPart
  coordinates := points8480
  checked := coordinatesOfList Representatives8480.representativesPart points8480 (by checked_rfl)
/-- The data at page 8512 of the chunked certificate array. -/
def page8512 : RepresentativePage block root flagsPresent where
  representatives := Representatives8512.representativesPart
  coordinates := points8512
  checked := coordinatesOfList Representatives8512.representativesPart points8512 (by checked_rfl)
/-- The data at page 8544 of the chunked certificate array. -/
def page8544 : RepresentativePage block root flagsPresent where
  representatives := Representatives8544.representativesPart
  coordinates := points8544
  checked := coordinatesOfList Representatives8544.representativesPart points8544 (by checked_rfl)
/-- The data at page 8576 of the chunked certificate array. -/
def page8576 : RepresentativePage block root flagsPresent where
  representatives := Representatives8576.representativesPart
  coordinates := points8576
  checked := coordinatesOfList Representatives8576.representativesPart points8576 (by checked_rfl)
/-- The data at page 8608 of the chunked certificate array. -/
def page8608 : RepresentativePage block root flagsPresent where
  representatives := Representatives8608.representativesPart
  coordinates := points8608
  checked := coordinatesOfList Representatives8608.representativesPart points8608 (by checked_rfl)
/-- The data at page 8640 of the chunked certificate array. -/
def page8640 : RepresentativePage block root flagsPresent where
  representatives := Representatives8640.representativesPart
  coordinates := points8640
  checked := coordinatesOfList Representatives8640.representativesPart points8640 (by checked_rfl)
/-- The data at page 8672 of the chunked certificate array. -/
def page8672 : RepresentativePage block root flagsPresent where
  representatives := Representatives8672.representativesPart
  coordinates := points8672
  checked := coordinatesOfList Representatives8672.representativesPart points8672 (by checked_rfl)
/-- The data at page 8704 of the chunked certificate array. -/
def page8704 : RepresentativePage block root flagsPresent where
  representatives := Representatives8704.representativesPart
  coordinates := points8704
  checked := coordinatesOfList Representatives8704.representativesPart points8704 (by checked_rfl)
/-- The data at page 8736 of the chunked certificate array. -/
def page8736 : RepresentativePage block root flagsPresent where
  representatives := Representatives8736.representativesPart
  coordinates := points8736
  checked := coordinatesOfList Representatives8736.representativesPart points8736 (by checked_rfl)
/-- The data at page 8768 of the chunked certificate array. -/
def page8768 : RepresentativePage block root flagsPresent where
  representatives := Representatives8768.representativesPart
  coordinates := points8768
  checked := coordinatesOfList Representatives8768.representativesPart points8768 (by checked_rfl)
/-- The data at page 8800 of the chunked certificate array. -/
def page8800 : RepresentativePage block root flagsPresent where
  representatives := Representatives8800.representativesPart
  coordinates := points8800
  checked := coordinatesOfList Representatives8800.representativesPart points8800 (by checked_rfl)
/-- The data at page 8832 of the chunked certificate array. -/
def page8832 : RepresentativePage block root flagsPresent where
  representatives := Representatives8832.representativesPart
  coordinates := points8832
  checked := coordinatesOfList Representatives8832.representativesPart points8832 (by checked_rfl)
/-- The data at page 8864 of the chunked certificate array. -/
def page8864 : RepresentativePage block root flagsPresent where
  representatives := Representatives8864.representativesPart
  coordinates := points8864
  checked := coordinatesOfList Representatives8864.representativesPart points8864 (by checked_rfl)
/-- The data at page 8896 of the chunked certificate array. -/
def page8896 : RepresentativePage block root flagsPresent where
  representatives := Representatives8896.representativesPart
  coordinates := points8896
  checked := coordinatesOfList Representatives8896.representativesPart points8896 (by checked_rfl)
/-- The data at page 8928 of the chunked certificate array. -/
def page8928 : RepresentativePage block root flagsPresent where
  representatives := Representatives8928.representativesPart
  coordinates := points8928
  checked := coordinatesOfList Representatives8928.representativesPart points8928 (by checked_rfl)
/-- The data at page 8960 of the chunked certificate array. -/
def page8960 : RepresentativePage block root flagsPresent where
  representatives := Representatives8960.representativesPart
  coordinates := points8960
  checked := coordinatesOfList Representatives8960.representativesPart points8960 (by checked_rfl)
/-- The data at page 8992 of the chunked certificate array. -/
def page8992 : RepresentativePage block root flagsPresent where
  representatives := Representatives8992.representativesPart
  coordinates := points8992
  checked := coordinatesOfList Representatives8992.representativesPart points8992 (by checked_rfl)
/-- The data at page 9024 of the chunked certificate array. -/
def page9024 : RepresentativePage block root flagsPresent where
  representatives := Representatives9024.representativesPart
  coordinates := points9024
  checked := coordinatesOfList Representatives9024.representativesPart points9024 (by checked_rfl)
/-- The data at page 9056 of the chunked certificate array. -/
def page9056 : RepresentativePage block root flagsPresent where
  representatives := Representatives9056.representativesPart
  coordinates := points9056
  checked := coordinatesOfList Representatives9056.representativesPart points9056 (by checked_rfl)
/-- The data at page 9088 of the chunked certificate array. -/
def page9088 : RepresentativePage block root flagsPresent where
  representatives := Representatives9088.representativesPart
  coordinates := points9088
  checked := coordinatesOfList Representatives9088.representativesPart points9088 (by checked_rfl)
/-- The data at page 9120 of the chunked certificate array. -/
def page9120 : RepresentativePage block root flagsPresent where
  representatives := Representatives9120.representativesPart
  coordinates := points9120
  checked := coordinatesOfList Representatives9120.representativesPart points9120 (by checked_rfl)
/-- The data at page 9152 of the chunked certificate array. -/
def page9152 : RepresentativePage block root flagsPresent where
  representatives := Representatives9152.representativesPart
  coordinates := points9152
  checked := coordinatesOfList Representatives9152.representativesPart points9152 (by checked_rfl)
/-- The data at page 9184 of the chunked certificate array. -/
def page9184 : RepresentativePage block root flagsPresent where
  representatives := Representatives9184.representativesPart
  coordinates := points9184
  checked := coordinatesOfList Representatives9184.representativesPart points9184 (by checked_rfl)
/-- The data at page 9216 of the chunked certificate array. -/
def page9216 : RepresentativePage block root flagsPresent where
  representatives := Representatives9216.representativesPart
  coordinates := points9216
  checked := coordinatesOfList Representatives9216.representativesPart points9216 (by checked_rfl)
/-- The data at page 9248 of the chunked certificate array. -/
def page9248 : RepresentativePage block root flagsPresent where
  representatives := Representatives9248.representativesPart
  coordinates := points9248
  checked := coordinatesOfList Representatives9248.representativesPart points9248 (by checked_rfl)
/-- The data at page 9280 of the chunked certificate array. -/
def page9280 : RepresentativePage block root flagsPresent where
  representatives := Representatives9280.representativesPart
  coordinates := points9280
  checked := coordinatesOfList Representatives9280.representativesPart points9280 (by checked_rfl)
/-- The data at page 9312 of the chunked certificate array. -/
def page9312 : RepresentativePage block root flagsPresent where
  representatives := Representatives9312.representativesPart
  coordinates := points9312
  checked := coordinatesOfList Representatives9312.representativesPart points9312 (by checked_rfl)
/-- The data at page 9344 of the chunked certificate array. -/
def page9344 : RepresentativePage block root flagsPresent where
  representatives := Representatives9344.representativesPart
  coordinates := points9344
  checked := coordinatesOfList Representatives9344.representativesPart points9344 (by checked_rfl)
/-- The data at page 9376 of the chunked certificate array. -/
def page9376 : RepresentativePage block root flagsPresent where
  representatives := Representatives9376.representativesPart
  coordinates := points9376
  checked := coordinatesOfList Representatives9376.representativesPart points9376 (by checked_rfl)
/-- The data at page 9408 of the chunked certificate array. -/
def page9408 : RepresentativePage block root flagsPresent where
  representatives := Representatives9408.representativesPart
  coordinates := points9408
  checked := coordinatesOfList Representatives9408.representativesPart points9408 (by checked_rfl)
/-- The data at page 9440 of the chunked certificate array. -/
def page9440 : RepresentativePage block root flagsPresent where
  representatives := Representatives9440.representativesPart
  coordinates := points9440
  checked := coordinatesOfList Representatives9440.representativesPart points9440 (by checked_rfl)
/-- The data at page 9472 of the chunked certificate array. -/
def page9472 : RepresentativePage block root flagsPresent where
  representatives := Representatives9472.representativesPart
  coordinates := points9472
  checked := coordinatesOfList Representatives9472.representativesPart points9472 (by checked_rfl)
/-- The data at page 9504 of the chunked certificate array. -/
def page9504 : RepresentativePage block root flagsPresent where
  representatives := Representatives9504.representativesPart
  coordinates := points9504
  checked := coordinatesOfList Representatives9504.representativesPart points9504 (by checked_rfl)
/-- The data at page 9536 of the chunked certificate array. -/
def page9536 : RepresentativePage block root flagsPresent where
  representatives := Representatives9536.representativesPart
  coordinates := points9536
  checked := coordinatesOfList Representatives9536.representativesPart points9536 (by checked_rfl)
/-- The data at page 9568 of the chunked certificate array. -/
def page9568 : RepresentativePage block root flagsPresent where
  representatives := Representatives9568.representativesPart
  coordinates := points9568
  checked := coordinatesOfList Representatives9568.representativesPart points9568 (by checked_rfl)
/-- The data at page 9600 of the chunked certificate array. -/
def page9600 : RepresentativePage block root flagsPresent where
  representatives := Representatives9600.representativesPart
  coordinates := points9600
  checked := coordinatesOfList Representatives9600.representativesPart points9600 (by checked_rfl)
/-- The data at page 9632 of the chunked certificate array. -/
def page9632 : RepresentativePage block root flagsPresent where
  representatives := Representatives9632.representativesPart
  coordinates := points9632
  checked := coordinatesOfList Representatives9632.representativesPart points9632 (by checked_rfl)
/-- The data at page 9664 of the chunked certificate array. -/
def page9664 : RepresentativePage block root flagsPresent where
  representatives := Representatives9664.representativesPart
  coordinates := points9664
  checked := coordinatesOfList Representatives9664.representativesPart points9664 (by checked_rfl)
/-- The data at page 9696 of the chunked certificate array. -/
def page9696 : RepresentativePage block root flagsPresent where
  representatives := Representatives9696.representativesPart
  coordinates := points9696
  checked := coordinatesOfList Representatives9696.representativesPart points9696 (by checked_rfl)
/-- The data at page 9728 of the chunked certificate array. -/
def page9728 : RepresentativePage block root flagsPresent where
  representatives := Representatives9728.representativesPart
  coordinates := points9728
  checked := coordinatesOfList Representatives9728.representativesPart points9728 (by checked_rfl)
/-- The data at page 9760 of the chunked certificate array. -/
def page9760 : RepresentativePage block root flagsPresent where
  representatives := Representatives9760.representativesPart
  coordinates := points9760
  checked := coordinatesOfList Representatives9760.representativesPart points9760 (by checked_rfl)
/-- The data at page 9792 of the chunked certificate array. -/
def page9792 : RepresentativePage block root flagsPresent where
  representatives := Representatives9792.representativesPart
  coordinates := points9792
  checked := coordinatesOfList Representatives9792.representativesPart points9792 (by checked_rfl)
/-- The data at page 9824 of the chunked certificate array. -/
def page9824 : RepresentativePage block root flagsPresent where
  representatives := Representatives9824.representativesPart
  coordinates := points9824
  checked := coordinatesOfList Representatives9824.representativesPart points9824 (by checked_rfl)
/-- The data at page 9856 of the chunked certificate array. -/
def page9856 : RepresentativePage block root flagsPresent where
  representatives := Representatives9856.representativesPart
  coordinates := points9856
  checked := coordinatesOfList Representatives9856.representativesPart points9856 (by checked_rfl)
/-- The data at page 9888 of the chunked certificate array. -/
def page9888 : RepresentativePage block root flagsPresent where
  representatives := Representatives9888.representativesPart
  coordinates := points9888
  checked := coordinatesOfList Representatives9888.representativesPart points9888 (by checked_rfl)
/-- The data at page 9920 of the chunked certificate array. -/
def page9920 : RepresentativePage block root flagsPresent where
  representatives := Representatives9920.representativesPart
  coordinates := points9920
  checked := coordinatesOfList Representatives9920.representativesPart points9920 (by checked_rfl)
/-- The data at page 9952 of the chunked certificate array. -/
def page9952 : RepresentativePage block root flagsPresent where
  representatives := Representatives9952.representativesPart
  coordinates := points9952
  checked := coordinatesOfList Representatives9952.representativesPart points9952 (by checked_rfl)
/-- The data at page 9984 of the chunked certificate array. -/
def page9984 : RepresentativePage block root flagsPresent where
  representatives := Representatives9984.representativesPart
  coordinates := points9984
  checked := coordinatesOfList Representatives9984.representativesPart points9984 (by checked_rfl)
/-- The data at page 10016 of the chunked certificate array. -/
def page10016 : RepresentativePage block root flagsPresent where
  representatives := Representatives10016.representativesPart
  coordinates := points10016
  checked := coordinatesOfList Representatives10016.representativesPart points10016 (by checked_rfl)
/-- The data at page 10048 of the chunked certificate array. -/
def page10048 : RepresentativePage block root flagsPresent where
  representatives := Representatives10048.representativesPart
  coordinates := points10048
  checked := coordinatesOfList Representatives10048.representativesPart points10048 (by checked_rfl)
/-- The data at page 10080 of the chunked certificate array. -/
def page10080 : RepresentativePage block root flagsPresent where
  representatives := Representatives10080.representativesPart
  coordinates := points10080
  checked := coordinatesOfList Representatives10080.representativesPart points10080 (by checked_rfl)
/-- The data at page 10112 of the chunked certificate array. -/
def page10112 : RepresentativePage block root flagsPresent where
  representatives := Representatives10112.representativesPart
  coordinates := points10112
  checked := coordinatesOfList Representatives10112.representativesPart points10112 (by checked_rfl)
/-- The data at page 10144 of the chunked certificate array. -/
def page10144 : RepresentativePage block root flagsPresent where
  representatives := Representatives10144.representativesPart
  coordinates := points10144
  checked := coordinatesOfList Representatives10144.representativesPart points10144 (by checked_rfl)
/-- The data at page 10176 of the chunked certificate array. -/
def page10176 : RepresentativePage block root flagsPresent where
  representatives := Representatives10176.representativesPart
  coordinates := points10176
  checked := coordinatesOfList Representatives10176.representativesPart points10176 (by checked_rfl)
/-- The data at page 10208 of the chunked certificate array. -/
def page10208 : RepresentativePage block root flagsPresent where
  representatives := Representatives10208.representativesPart
  coordinates := points10208
  checked := coordinatesOfList Representatives10208.representativesPart points10208 (by checked_rfl)

/-- The checked representative pages from 8192 to 10208, in row order. -/
def pagesFrom8192 : Array (RepresentativePage block root flagsPresent) :=
  #[page8192, page8224, page8256, page8288, page8320, page8352, page8384, page8416, page8448,
    page8480, page8512, page8544, page8576, page8608, page8640, page8672, page8704, page8736,
    page8768, page8800, page8832, page8864, page8896, page8928, page8960, page8992, page9024,
    page9056, page9088, page9120, page9152, page9184, page9216, page9248, page9280, page9312,
    page9344, page9376, page9408, page9440, page9472, page9504, page9536, page9568, page9600,
    page9632, page9664, page9696, page9728, page9760, page9792, page9824, page9856, page9888,
    page9920, page9952, page9984, page10016, page10048, page10080, page10112, page10144, page10176,
    page10208]

/-- The numerical coordinates from pages 8192 to 10208, in the same order. -/
def numericFrom8192 : Array (Array (ℕ × ℕ)) :=
  #[points8192, points8224, points8256, points8288, points8320, points8352, points8384, points8416,
    points8448, points8480, points8512, points8544, points8576, points8608, points8640, points8672,
    points8704, points8736, points8768, points8800, points8832, points8864, points8896, points8928,
    points8960, points8992, points9024, points9056, points9088, points9120, points9152, points9184,
    points9216, points9248, points9280, points9312, points9344, points9376, points9408, points9440,
    points9472, points9504, points9536, points9568, points9600, points9632, points9664, points9696,
    points9728, points9760, points9792, points9824, points9856, points9888, points9920, points9952,
    points9984, points10016, points10048, points10080, points10112, points10144, points10176,
    points10208]

theorem coordinatesFrom8192 :
    pagesFrom8192.map (fun page => page.coordinates) = numericFrom8192 := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block337

end
