/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x11Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group0 : List Cut :=
  r0x11Chunk0 ++ r0x11Chunk1 ++ r0x11Chunk2 ++ r0x11Chunk3 ++ r0x11Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group0Mask : Nat :=
  sunMask% [
    "1z51/80500010e000000b60000019025c04c5b80000006e05d47z27/10000120000000480002z72/",
    "4z70/8488212208910000014408000c41000002208000008z41/4z16/7308z14/400000000024920",
    "00000800202200088z21/140008z11/2z54/98az24/18a00000a2800280880022z26/2z19/1z29/4",
    "z105/"]

theorem r0x11Group0_checked : removed layer0 (5,3,3) r0x11Group0 = r0x11Group0Mask := by
  simp only [r0x11Group0, removed_append,
    r0x11Chunk0_checked, r0x11Chunk1_checked, r0x11Chunk2_checked, r0x11Chunk3_checked,
    r0x11Chunk4_checked]
  unfold r0x11Group0Mask
  decide +kernel

end Sun273568.Prune19
