/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x6Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group3 : List Cut :=
  r0x6Chunk15 ++ r0x6Chunk16 ++ r0x6Chunk17 ++ r0x6Chunk18 ++ r0x6Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group3Mask : Nat :=
  sunMask% [
    "2820000c0000008z25/5000004z24/11z26/48000000c2000084z30/6140004280bz36/160000060",
    "0400000002000400800240000000002000000001z28/14z24/1010000000002200002b4040400000",
    "08z18/4z25/900181000102008z26/102002088z17/a8000000030208100114z10/14522z16/4000",
    "002z19/200000000011z18/101z31/8z24/81001048020000008z21/4040002401z28/1z38/8z22/",
    "19z10/150800000480205z2497/"]

theorem r0x6Group3_checked : removed layer0 (3,0,1) r0x6Group3 = r0x6Group3Mask := by
  simp only [r0x6Group3, removed_append,
    r0x6Chunk15_checked, r0x6Chunk16_checked, r0x6Chunk17_checked, r0x6Chunk18_checked,
    r0x6Chunk19_checked]
  unfold r0x6Group3Mask
  decide +kernel

end Sun273568.Prune17
