/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group3 : List Cut :=
  r0x6Chunk15 ++ r0x6Chunk16 ++ r0x6Chunk17 ++ r0x6Chunk18 ++ r0x6Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group3Mask : Nat :=
  sunMask% [
    "c0000120008400004200000008z12/1z16/1z20/2140028028z29/800500000000028z30/8z24/42",
    "800500fz12/8z14/28000090000504003z38/100080000000cz31/1000002z21/24204z12/800000",
    "00302040000004z10/22804010000221z18/1080000400103z13/4080081z23/802z15/2z10/2800",
    "0005z13/9z33/2z44/100000004400000880000100000102001z13/4004008000120041000000000",
    "800000008z18/4z32/a000200000003000002008800020004010000100002002z2434/"]

theorem r0x6Group3_checked : removed layer0 (3,0,1) r0x6Group3 = r0x6Group3Mask := by
  simp only [r0x6Group3, removed_append,
    r0x6Chunk15_checked, r0x6Chunk16_checked, r0x6Chunk17_checked, r0x6Chunk18_checked,
    r0x6Chunk19_checked]
  unfold r0x6Group3Mask
  decide +kernel

end Sun273568.Prune29
