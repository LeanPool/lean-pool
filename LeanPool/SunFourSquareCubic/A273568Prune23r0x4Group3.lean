/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x4Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group3 : List Cut :=
  r0x4Chunk15 ++ r0x4Chunk16 ++ r0x4Chunk17 ++ r0x4Chunk18 ++ r0x4Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group3Mask : Nat :=
  sunMask% [
    "1z15/2z42/81z55/104z11/48z16/4000008z41/4z11/2140280000000008z35/1000000004cz16/",
    "6000018z36/3800000004000000000c0000010082z12/10812880014400000000030020000082100",
    "0201a10001048000204240009800000000100b0082008z15/1001000000401100001004000003z19",
    "/4z16/10520005000000520000000008800001908020808z14/211ccz14/10009090216400100013",
    "z2778/"]

theorem r0x4Group3_checked : removed layer0 (2,1,4) r0x4Group3 = r0x4Group3Mask := by
  simp only [r0x4Group3, removed_append,
    r0x4Chunk15_checked, r0x4Chunk16_checked, r0x4Chunk17_checked, r0x4Chunk18_checked,
    r0x4Chunk19_checked]
  unfold r0x4Group3Mask
  decide +kernel

end Sun273568.Prune23
