/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x10Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group6 : List Cut :=
  r0x10Chunk30 ++ r0x10Chunk31 ++ r0x10Chunk32 ++ r0x10Chunk33 ++ r0x10Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group6Mask : Nat :=
  sunMask% [
    "808z32/8z10/1z21/480204006040000401000081z14/2z10/8102z50/8z65/1z122/210200004z4",
    "0/7z31/c008z47/2000000304z51/8z47/1z242/1100008z77/108z12/1z19/c0800000004000085",
    "z29/200000a020001z16/4z87/100004002000001z18/1z14/2z36/20401000000002z66/8z10/19",
    "00004z11/2100100004z16/208z12/b0000000222005905c8z10/10040011000011080000000004z",
    "4713/"]

theorem r0x10Group6_checked : removed layer0 (5,2,5) r0x10Group6 = r0x10Group6Mask := by
  simp only [r0x10Group6, removed_append,
    r0x10Chunk30_checked, r0x10Chunk31_checked, r0x10Chunk32_checked, r0x10Chunk33_checked,
    r0x10Chunk34_checked]
  unfold r0x10Group6Mask
  decide +kernel

end Sun273568.Prune23
