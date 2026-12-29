/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x7Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group0 : List Cut :=
  r0x7Chunk0 ++ r0x7Chunk1 ++ r0x7Chunk2 ++ r0x7Chunk3 ++ r0x7Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group0Mask : Nat :=
  sunMask% [
    "1004020808004z51/4100000002800080008010800000010000000004122000000001a0844003000",
    "002200200040c00000831000944000000010400008z15/az10/2008000000008z29/2z12/8z24/80",
    "00000002z13/800801z25/5200000000400066200c0008z29/80001904012z23/84040000000101z",
    "12/4z69/5z11/2z10/1000002200006000101000204220014z13/500000800205z10/1000005z13/",
    "40042z10/1z12/8z17/20c41880000000004400"]

theorem r0x7Group0_checked : removed layer0 (3,3,5) r0x7Group0 = r0x7Group0Mask := by
  simp only [r0x7Group0, removed_append,
    r0x7Chunk0_checked, r0x7Chunk1_checked, r0x7Chunk2_checked, r0x7Chunk3_checked,
    r0x7Chunk4_checked]
  unfold r0x7Group0Mask
  decide +kernel

end Sun273568.Prune19
