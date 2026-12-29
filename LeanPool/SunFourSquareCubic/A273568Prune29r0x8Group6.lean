/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group6 : List Cut :=
  r0x8Chunk30 ++ r0x8Chunk31 ++ r0x8Chunk32 ++ r0x8Chunk33 ++ r0x8Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group6Mask : Nat :=
  sunMask% [
    "6490004080101040002z14/c40000881040200001z46/101000000008z29/91000000200004z100/",
    "4z12/400001z82/1z19/88z19/8z24/2z79/1z27/6a1z14/38z36/11284a00204028008001000800",
    "082aa000000020001000000001208080000002z19/414000a2z19/44000200010000000100008000",
    "000030224a00000000400800404z14/192589000080000000028460004000002z12/80000008z25/",
    "180100800080004z6381/"]

theorem r0x8Group6_checked : removed layer0 (4,0,4) r0x8Group6 = r0x8Group6Mask := by
  simp only [r0x8Group6, removed_append,
    r0x8Chunk30_checked, r0x8Chunk31_checked, r0x8Chunk32_checked, r0x8Chunk33_checked,
    r0x8Chunk34_checked]
  unfold r0x8Group6Mask
  decide +kernel

end Sun273568.Prune29
