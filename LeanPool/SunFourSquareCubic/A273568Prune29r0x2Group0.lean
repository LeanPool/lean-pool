/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group0 : List Cut :=
  r0x2Chunk0 ++ r0x2Chunk1 ++ r0x2Chunk2 ++ r0x2Chunk3 ++ r0x2Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group0Mask : Nat :=
  sunMask% [
    "4z28/2z38/208z43/60202z10/4z31/1010101z24/1z149/1z15/az30/2z22/2z19/c809ae000000",
    "001008400008z15/a4z18/4z12/200000003208044080000000809z12/8088002020003a12900000",
    "0044202000000014z16/21210118ca04010140400000200002b00004z29/18060800000010000000",
    "2z65/4z13/2200000000c0142z11/200000100508004z14/2z21/80001e004z124/8z18/201z76/"]

theorem r0x2Group0_checked : removed layer0 (1,0,3) r0x2Group0 = r0x2Group0Mask := by
  simp only [r0x2Group0, removed_append,
    r0x2Chunk0_checked, r0x2Chunk1_checked, r0x2Chunk2_checked, r0x2Chunk3_checked,
    r0x2Chunk4_checked]
  unfold r0x2Group0Mask
  decide +kernel

end Sun273568.Prune29
