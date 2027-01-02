/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x2Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group0 : List Cut :=
  r0x2Chunk0 ++ r0x2Chunk1 ++ r0x2Chunk2 ++ r0x2Chunk3 ++ r0x2Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group0Mask : Nat :=
  sunMask% [
    "10000082z15/4z11/20000002z18/90000000082220000181z15/2c008000040100008404z13/42z",
    "36/110000000002z31/24000002000008z48/8006z98/1z10/1z39/400000200000400000002008z",
    "41/504000000az15/4000000002200800080000002z21/200002z11/100000001z22/20040000088",
    "4c0000001000608z13/48z11/2204c00001c0100000080000000002z158/20000003z41/802z37/4",
    "z90/4z38/20d021101a0000110000000505000000008z59/4z11/1002z22/80002000001z31/1030",
    "02000004040000000002z16/4z83/"]

theorem r0x2Group0_checked : removed layer0 (1,0,3) r0x2Group0 = r0x2Group0Mask := by
  simp only [r0x2Group0, removed_append,
    r0x2Chunk0_checked, r0x2Chunk1_checked, r0x2Chunk2_checked, r0x2Chunk3_checked,
    r0x2Chunk4_checked]
  unfold r0x2Group0Mask
  decide +kernel

end Sun273568.Prune17
