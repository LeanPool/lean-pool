/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x7Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group0 : List Cut :=
  r0x7Chunk0 ++ r0x7Chunk1 ++ r0x7Chunk2 ++ r0x7Chunk3 ++ r0x7Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group0Mask : Nat :=
  sunMask% [
    "8z20/1000004z18/14z23/9000000028008z94/84000414000800008z14/9001000000020000014z",
    "15/420201084410000800000022z11/8000000008c4z13/e400000184802z40/84z13/4602000000",
    "4z41/4z36/14008z14/800020800000006z12/208z21/4z13/220000880000000020000009z41/12",
    "81z22/1020000000004z68/204z15/44z20/200800000004z28/80000008z61/10000000594800c2",
    "00082400c000000080800100000002001z22/2000001z35/2z12/8z20/10000080000002z36/6000",
    "000004000"]

theorem r0x7Group0_checked : removed layer0 (3,3,5) r0x7Group0 = r0x7Group0Mask := by
  simp only [r0x7Group0, removed_append,
    r0x7Chunk0_checked, r0x7Chunk1_checked, r0x7Chunk2_checked, r0x7Chunk3_checked,
    r0x7Chunk4_checked]
  unfold r0x7Group0Mask
  decide +kernel

end Sun273568.Prune23
