/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x11Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group0 : List Cut :=
  r0x11Chunk0 ++ r0x11Chunk1 ++ r0x11Chunk2 ++ r0x11Chunk3 ++ r0x11Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group0Mask : Nat :=
  sunMask% [
    "8ez14/1z17/108487z208/48z14/10031c0000000020040000080002000022120400041004z13/10",
    "000020401z12/12z13/11000002z31/4000008z23/1002000cz11/2z107/1z27/804z14/20208z23",
    "/24z13/2z21/19200012409000001z61/4z14/4z67/4z26/2004004080000000900120c4z92/208z",
    "15/2202z27/8z18/480000000009001z24/400000000010011000008z20/405001z17/2z22/4004z",
    "34/102z10/8z63/4z11/2z63/b0230200081008z29/1z17/"]

theorem r0x11Group0_checked : removed layer0 (5,3,3) r0x11Group0 = r0x11Group0Mask := by
  simp only [r0x11Group0, removed_append,
    r0x11Chunk0_checked, r0x11Chunk1_checked, r0x11Chunk2_checked, r0x11Chunk3_checked,
    r0x11Chunk4_checked]
  unfold r0x11Group0Mask
  decide +kernel

end Sun273568.Prune17
