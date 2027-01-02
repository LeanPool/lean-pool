/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x11Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group4 : List Cut :=
  r0x11Chunk20 ++ r0x11Chunk21 ++ r0x11Chunk22 ++ r0x11Chunk23 ++ r0x11Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group4Mask : Nat :=
  sunMask% [
    "8z10/2040000014300100001z11/2z11/13z16/2000016000b06z24/880000000010000000020000",
    "000028z49/302000080000000140000088080008000500204080002z10/101z25/1z14/a586z13/8",
    "0a000000802008202000010200100008000000010000002z47/2z11/1000040000000024020c100a",
    "0000000401004z23/az53/1082009z25/5002008002z61/400060002z11/4z15/124000000058z18",
    "/240000000900061z11/2420202z36/40cz2746/"]

theorem r0x11Group4_checked : removed layer0 (5,3,3) r0x11Group4 = r0x11Group4Mask := by
  simp only [r0x11Group4, removed_append,
    r0x11Chunk20_checked, r0x11Chunk21_checked, r0x11Chunk22_checked, r0x11Chunk23_checked,
    r0x11Chunk24_checked]
  unfold r0x11Group4Mask
  decide +kernel

end Sun273568.Prune19
