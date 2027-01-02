/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group0 : List Cut :=
  r0x11Chunk0 ++ r0x11Chunk1 ++ r0x11Chunk2 ++ r0x11Chunk3 ++ r0x11Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group0Mask : Nat :=
  sunMask% [
    "21000080100088z12/4z24/8048e02088z10/88z10/410000018010000002000084z17/8a802z26/",
    "a8000000100000001060a000000010000000002400000006z10/1z74/4z46/a10050000000010482",
    "z34/1728a00000a0000000482100a145000000020001000001z47/2002z17/22z11/2z42/4z42/ac",
    "40000800000031000000220008z39/1474z27/404000000003az16/60004z38/80204z41/403z21/",
    "8z14/8z14/"]

theorem r0x11Group0_checked : removed layer0 (5,3,3) r0x11Group0 = r0x11Group0Mask := by
  simp only [r0x11Group0, removed_append,
    r0x11Chunk0_checked, r0x11Chunk1_checked, r0x11Chunk2_checked, r0x11Chunk3_checked,
    r0x11Chunk4_checked]
  unfold r0x11Group0Mask
  decide +kernel

end Sun273568.Prune29
