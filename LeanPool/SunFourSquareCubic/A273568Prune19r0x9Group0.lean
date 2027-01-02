/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x9Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group0 : List Cut :=
  r0x9Chunk0 ++ r0x9Chunk1 ++ r0x9Chunk2 ++ r0x9Chunk3 ++ r0x9Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group0Mask : Nat :=
  sunMask% [
    "8224208z13/8000000008200000000020000000001446z21/31181222000000c01414e0000011840",
    "00000000c201000400e108154000630400008z22/8040010080001z19/388840000002404048222c",
    "090009800000200004101010001000203z10/10800004005000000001z10/1820014z16/10e03000",
    "02z10/100300080002z12/410080004000004000"]

theorem r0x9Group0_checked : removed layer0 (4,1,2) r0x9Group0 = r0x9Group0Mask := by
  simp only [r0x9Group0, removed_append,
    r0x9Chunk0_checked, r0x9Chunk1_checked, r0x9Chunk2_checked, r0x9Chunk3_checked,
    r0x9Chunk4_checked]
  unfold r0x9Group0Mask
  decide +kernel

end Sun273568.Prune19
