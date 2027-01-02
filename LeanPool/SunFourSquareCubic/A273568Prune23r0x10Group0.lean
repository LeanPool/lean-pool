/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x10Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group0 : List Cut :=
  r0x10Chunk0 ++ r0x10Chunk1 ++ r0x10Chunk2 ++ r0x10Chunk3 ++ r0x10Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group0Mask : Nat :=
  sunMask% [
    "144020080014z23/5z17/400006a820000000140128080000100002z12/200000000406z21/10002",
    "z19/8000000000242z22/40200010030800000480000040000000008000000002042z13/48400008",
    "z10/2z11/2z12/8z26/1000000002002z16/401004000c0000001z31/12494000000002092000000",
    "01z16/10024z25/200000002200200000040000000001004z39/6880000000010000608000410000",
    "00004z74/8042000048z23/100000020000024000008z80/1002z26/4000000000104z22/4000000",
    "00102000808z32/800000004400000000900000000"]

theorem r0x10Group0_checked : removed layer0 (5,2,5) r0x10Group0 = r0x10Group0Mask := by
  simp only [r0x10Group0, removed_append,
    r0x10Chunk0_checked, r0x10Chunk1_checked, r0x10Chunk2_checked, r0x10Chunk3_checked,
    r0x10Chunk4_checked]
  unfold r0x10Group0Mask
  decide +kernel

end Sun273568.Prune23
