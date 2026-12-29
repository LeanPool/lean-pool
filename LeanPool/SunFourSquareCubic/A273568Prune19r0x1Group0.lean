/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x1Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group0 : List Cut :=
  r0x1Chunk0 ++ r0x1Chunk1 ++ r0x1Chunk2 ++ r0x1Chunk3 ++ r0x1Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group0Mask : Nat :=
  sunMask% [
    "1z21/5000000001z25/2000280100001004z18/4z18/4z29/40001004z28/2z85/4z23/48z17/400",
    "0100004z18/4z26/148z13/130002089z10/4084z15/21z21/20084000000420000000003z12/200",
    "1000000000408z18/48z12/4z106/200010001000b00000c2z14/840800009z71/2z32/8z15/1000",
    "1z15/8z10/2z36/41000008z11/8000000002z38/4000000004z17/20008z37/8000110020001000",
    "02000000004040000008z12/8z36/6100000000c804302z54/400000000012008z19/8z23/c04030",
    "000006z11/10000020008042z18/42z70/"]

theorem r0x1Group0_checked : removed layer0 (0,4,4) r0x1Group0 = r0x1Group0Mask := by
  simp only [r0x1Group0, removed_append,
    r0x1Chunk0_checked, r0x1Chunk1_checked, r0x1Chunk2_checked, r0x1Chunk3_checked,
    r0x1Chunk4_checked]
  unfold r0x1Group0Mask
  decide +kernel

end Sun273568.Prune19
