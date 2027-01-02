/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group1 : List Cut :=
  r0x10Chunk5 ++ r0x10Chunk6 ++ r0x10Chunk7 ++ r0x10Chunk8 ++ r0x10Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group1Mask : Nat :=
  sunMask% [
    "400484z11/2100210000001810000000002z73/2z10/c80100009422508800000008c03190900000",
    "08z46/4088z17/az11/8000000400000080001z13/99az15/2z31/4218z22/250414100010004100",
    "0064z48/1002020100000000042404z10/9z12/100004000000001000000002z47/1080400449100",
    "58z23/1z22/4z35/4b508814a00000000094z11/84000000c00000001a8z785/"]

theorem r0x10Group1_checked : removed layer0 (5,2,5) r0x10Group1 = r0x10Group1Mask := by
  simp only [r0x10Group1, removed_append,
    r0x10Chunk5_checked, r0x10Chunk6_checked, r0x10Chunk7_checked, r0x10Chunk8_checked,
    r0x10Chunk9_checked]
  unfold r0x10Group1Mask
  decide +kernel

end Sun273568.Prune29
