/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group8 : List Cut :=
  r0x11Chunk40 ++ r0x11Chunk41 ++ r0x11Chunk42 ++ r0x11Chunk43 ++ r0x11Chunk44

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group8Mask : Nat :=
  sunMask% [
    "3030124200000008000000810106001z14/8z33/240020105044880008030000140c8000000a0000",
    "000304680000865z16/492040022z23/81440400000000aa06500900000000080242z13/22864000",
    "14040000008008232z23/1004z18/8021z11/8001250008000080000000004002000000a4z19/2z1",
    "2/4z16/54000000000120020000000121100206z6144/"]

theorem r0x11Group8_checked : removed layer0 (5,3,3) r0x11Group8 = r0x11Group8Mask := by
  simp only [r0x11Group8, removed_append,
    r0x11Chunk40_checked, r0x11Chunk41_checked, r0x11Chunk42_checked, r0x11Chunk43_checked,
    r0x11Chunk44_checked]
  unfold r0x11Group8Mask
  decide +kernel

end Sun273568.Prune29
