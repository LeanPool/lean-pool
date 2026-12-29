/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group4 : List Cut :=
  r0x11Chunk20 ++ r0x11Chunk21 ++ r0x11Chunk22 ++ r0x11Chunk23 ++ r0x11Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group4Mask : Nat :=
  sunMask% [
    "823z35/2888z23/4460040200008008z70/802z11/2z18/1z61/4400004z16/40000000900000400",
    "00000002z54/8800000000200002000000001z59/250az20/1008z12/42800000009z14/4004z64/",
    "32104z10/1030608c18000000000c1z10/104010000000001z48/c28220000029411108020000050",
    "0400000000802000001z12/2z19/4894z27/894z13/1z11/1200040000000002z33/8z30/1028z13",
    "/28z36/8z15/2000009c00bz3244/"]

theorem r0x11Group4_checked : removed layer0 (5,3,3) r0x11Group4 = r0x11Group4Mask := by
  simp only [r0x11Group4, removed_append,
    r0x11Chunk20_checked, r0x11Chunk21_checked, r0x11Chunk22_checked, r0x11Chunk23_checked,
    r0x11Chunk24_checked]
  unfold r0x11Group4Mask
  decide +kernel

end Sun273568.Prune29
