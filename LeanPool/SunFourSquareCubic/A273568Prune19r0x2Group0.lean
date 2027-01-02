/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x2Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group0 : List Cut :=
  r0x2Chunk0 ++ r0x2Chunk1 ++ r0x2Chunk2 ++ r0x2Chunk3 ++ r0x2Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group0Mask : Nat :=
  sunMask% [
    "8000c240028000c52z28/82800005z11/800180010000001002003z10/4z18/10802z13/120040a0",
    "04z15/2z17/4000008010004028028000082200000281400004z26/2848200110004z29/10000000",
    "6444220001z39/2z13/2z88/4z90/800000000102000000244z139/4024z15/11022000000008z13",
    "4/1z34/a000000408001201a00000006z22/80000000001000004346003z39/1z26/22z20/b30002",
    "0008z65/2z24/400000"]

theorem r0x2Group0_checked : removed layer0 (1,0,3) r0x2Group0 = r0x2Group0Mask := by
  simp only [r0x2Group0, removed_append,
    r0x2Chunk0_checked, r0x2Chunk1_checked, r0x2Chunk2_checked, r0x2Chunk3_checked,
    r0x2Chunk4_checked]
  unfold r0x2Group0Mask
  decide +kernel

end Sun273568.Prune19
