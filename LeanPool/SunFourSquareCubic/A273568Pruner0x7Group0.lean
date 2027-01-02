/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x7Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group0 : List Cut :=
  r0x7Chunk0 ++ r0x7Chunk1 ++ r0x7Chunk2 ++ r0x7Chunk3 ++ r0x7Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group0Mask : Nat :=
  sunMask% [
    "az60/8z20/200az21/2c0002034z45/80000000002002z18/a0a0000000010700000180800000000",
    "0208z19/90004410000400000000cz19/10204z23/808z40/1z26/10000040000080000000080000",
    "00001z12/4z41/88z69/1008e4c0930000009000000200c010002000000002004001800000c8z11/",
    "8z13/8c0000008z25/c200000010008z17/40000000808001z33/8z33/414002100000080000034z",
    "11/41z12/40440111000080000002200000008000000cz14/420a02z12/"]

theorem r0x7Group0_checked : removed layer0 (3,3,5) r0x7Group0 = r0x7Group0Mask := by
  simp only [r0x7Group0, removed_append,
    r0x7Chunk0_checked, r0x7Chunk1_checked, r0x7Chunk2_checked, r0x7Chunk3_checked,
    r0x7Chunk4_checked]
  unfold r0x7Group0Mask
  decide +kernel

end Sun273568.Prune17
