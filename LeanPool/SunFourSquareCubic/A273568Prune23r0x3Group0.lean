/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x3Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group0 : List Cut :=
  r0x3Chunk0 ++ r0x3Chunk1 ++ r0x3Chunk2 ++ r0x3Chunk3 ++ r0x3Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group0Mask : Nat :=
  sunMask% [
    "12200801z25/8820000448800224c010000000260004081000804002000000004z11/40800000000",
    "81c48000a0400000810816z80/100080000009004z10/511400000000808000044z14/1z10/1c000",
    "0000808000000240044200202300009840000e200000188880000001z21/2000100004z55/8420c0",
    "00000000508300000000841800020cz10/742001z90/2400010024z36/80"]

theorem r0x3Group0_checked : removed layer0 (1,2,4) r0x3Group0 = r0x3Group0Mask := by
  simp only [r0x3Group0, removed_append,
    r0x3Chunk0_checked, r0x3Chunk1_checked, r0x3Chunk2_checked, r0x3Chunk3_checked,
    r0x3Chunk4_checked]
  unfold r0x3Group0Mask
  decide +kernel

end Sun273568.Prune23
