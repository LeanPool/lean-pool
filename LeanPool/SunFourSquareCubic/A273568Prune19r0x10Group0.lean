/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x10Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group0 : List Cut :=
  r0x10Chunk0 ++ r0x10Chunk1 ++ r0x10Chunk2 ++ r0x10Chunk3 ++ r0x10Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group0Mask : Nat :=
  sunMask% [
    "204z40/61200800102000200000000034480508001000011000001z18/100001z17/2104000908z1",
    "5/42002008001800200020020020200000000018114000008a040000000100000000az10/102z19/",
    "4c08800000304004001z10/20000000100602100001z80/8600000404z12/680000008z32/8z22/5",
    "0000000282800044000000002140052c80004004000000081100101032z10/806800450080000062",
    "00"]

theorem r0x10Group0_checked : removed layer0 (5,2,5) r0x10Group0 = r0x10Group0Mask := by
  simp only [r0x10Group0, removed_append,
    r0x10Chunk0_checked, r0x10Chunk1_checked, r0x10Chunk2_checked, r0x10Chunk3_checked,
    r0x10Chunk4_checked]
  unfold r0x10Group0Mask
  decide +kernel

end Sun273568.Prune19
