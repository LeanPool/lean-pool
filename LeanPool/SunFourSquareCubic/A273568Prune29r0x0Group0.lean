/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group0 : List Cut :=
  r0x0Chunk0 ++ r0x0Chunk1 ++ r0x0Chunk2 ++ r0x0Chunk3 ++ r0x0Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group0Mask : Nat :=
  sunMask% [
    "4z12/240088z98/4z32/104c04z36/100b2000b2z19/410088800000064002480000080000100000",
    "4z16/200az13/10008z28/4000400000000414000000000500000001az77/4z72/8z31/9z30/8000",
    "180100400010000002008z56/1z52/100024z10/128z45/4z12/2000004z46/28z42/4z52/28z21/",
    "1z24/8z10/2020000108z80/1010400000000082z18/2z19/c031z31/22198021a8z15/420000001",
    "10000001d0044a020001z88/2z11/8z12/"]

theorem r0x0Group0_checked : removed layer0 (0,1,3) r0x0Group0 = r0x0Group0Mask := by
  simp only [r0x0Group0, removed_append,
    r0x0Chunk0_checked, r0x0Chunk1_checked, r0x0Chunk2_checked, r0x0Chunk3_checked,
    r0x0Chunk4_checked]
  unfold r0x0Group0Mask
  decide +kernel

end Sun273568.Prune29
