/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group5 : List Cut :=
  r0x11Chunk25 ++ r0x11Chunk26 ++ r0x11Chunk27 ++ r0x11Chunk28 ++ r0x11Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group5Mask : Nat :=
  sunMask% [
    "d00000000280006180000008a00c000000002800080002000000400010000004002011a000032800",
    "0224801001000324000000010008100480000000240348090002c000001001a0000500802z12/20c",
    "8z10/419z26/1418z34/100020800006400000000cz25/2804z55/28000004182000004z46/21z30",
    "/2z16/200000048020001z65/804z12/1z27/2z26/c4z64/2000060040011000001z16/1046z4227",
    "/"]

theorem r0x11Group5_checked : removed layer0 (5,3,3) r0x11Group5 = r0x11Group5Mask := by
  simp only [r0x11Group5, removed_append,
    r0x11Chunk25_checked, r0x11Chunk26_checked, r0x11Chunk27_checked, r0x11Chunk28_checked,
    r0x11Chunk29_checked]
  unfold r0x11Group5Mask
  decide +kernel

end Sun273568.Prune29
