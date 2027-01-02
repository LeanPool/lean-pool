/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x6Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group1 : List Cut :=
  r0x6Chunk5 ++ r0x6Chunk6 ++ r0x6Chunk7 ++ r0x6Chunk8 ++ r0x6Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group1Mask : Nat :=
  sunMask% [
    "4z13/100000002020008z20/2z22/404z10/100008z74/8z26/1z44/2z13/8z78/6z17/8z15/4840",
    "8240800002z10/408000002z10/322604001z10/2z19/22z13/8z30/60060000008z19/640948122",
    "04800000044991004880000600000008000000012z21/21940000012800a00000000200000004z38",
    "/1z15/48022808000200408z49/4z11/100000422008z17/c80200001008400200000001z29/1z60",
    "/1000c0000001z26/8z15/2z32/10000100000044z894/"]

theorem r0x6Group1_checked : removed layer0 (3,0,1) r0x6Group1 = r0x6Group1Mask := by
  simp only [r0x6Group1, removed_append,
    r0x6Chunk5_checked, r0x6Chunk6_checked, r0x6Chunk7_checked, r0x6Chunk8_checked,
    r0x6Chunk9_checked]
  unfold r0x6Group1Mask
  decide +kernel

end Sun273568.Prune17
