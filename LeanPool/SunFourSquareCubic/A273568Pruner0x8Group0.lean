/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x8Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group0 : List Cut :=
  r0x8Chunk0 ++ r0x8Chunk1 ++ r0x8Chunk2 ++ r0x8Chunk3 ++ r0x8Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group0Mask : Nat :=
  sunMask% [
    "1000a004z41/10130000000026040480006000000408100c02z41/4z24/50000004z41/4008z23/5",
    "4002801z23/8c0000022000600008z25/c8250400004z131/8z12/110002z59/1z26/22000a05000",
    "000080821404z41/1z65/9000008000000020000000020002401z10/2z68/2z36/20000008z16/80",
    "0003011862180880000000040080000008z35/4z48/2049z23/120004z71/4008z18/34c00029824",
    "000300004000"]

theorem r0x8Group0_checked : removed layer0 (4,0,4) r0x8Group0 = r0x8Group0Mask := by
  simp only [r0x8Group0, removed_append,
    r0x8Chunk0_checked, r0x8Chunk1_checked, r0x8Chunk2_checked, r0x8Chunk3_checked,
    r0x8Chunk4_checked]
  unfold r0x8Group0Mask
  decide +kernel

end Sun273568.Prune17
