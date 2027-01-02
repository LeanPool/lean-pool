/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group1 : List Cut :=
  r0x2Chunk5 ++ r0x2Chunk6 ++ r0x2Chunk7 ++ r0x2Chunk8 ++ r0x2Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group1Mask : Nat :=
  sunMask% [
    "43000086z14/44020000000030000000002z24/6000000486z29/20004800000090420086z13/3z1",
    "8/2z15/10400000000800044000000050000004c00800008008z17/28z10/2409000002048000000",
    "001a0000004000000404z31/2020800020800028z24/202000000800808z12/8z10/404z36/808z1",
    "4/a00000000a080082000080010010000000080000000006z160/a204z21/2z12/204z246/2z54/1",
    "0000008z15/2z29/40804z19/24z11/200208z28/300072z17/641z92/8z23/2z1199/"]

theorem r0x2Group1_checked : removed layer0 (1,0,3) r0x2Group1 = r0x2Group1Mask := by
  simp only [r0x2Group1, removed_append,
    r0x2Chunk5_checked, r0x2Chunk6_checked, r0x2Chunk7_checked, r0x2Chunk8_checked,
    r0x2Chunk9_checked]
  unfold r0x2Group1Mask
  decide +kernel

end Sun273568.Prune29
