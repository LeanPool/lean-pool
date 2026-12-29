/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group0 : List Cut :=
  r0x8Chunk0 ++ r0x8Chunk1 ++ r0x8Chunk2 ++ r0x8Chunk3 ++ r0x8Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group0Mask : Nat :=
  sunMask% [
    "102z85/2z12/810a00004000040914z39/a000001005080004528061000008100001409008000040",
    "000000001z22/4004az15/25z45/14000004z24/4z17/1z12/8z18/200010001z68/220000000002",
    "8500000004z14/22z18/100000000040000002001z31/34z37/14000000800100000000084000004",
    "z23/2z23/2z27/1z14/20002a1142000040008z48/cz54/1z56/80108z17/42z32/2z15/10100200",
    "2908z21/24az35/8z11/1280025000028z15/8z24/8z33/8z37/"]

theorem r0x8Group0_checked : removed layer0 (4,0,4) r0x8Group0 = r0x8Group0Mask := by
  simp only [r0x8Group0, removed_append,
    r0x8Chunk0_checked, r0x8Chunk1_checked, r0x8Chunk2_checked, r0x8Chunk3_checked,
    r0x8Chunk4_checked]
  unfold r0x8Group0Mask
  decide +kernel

end Sun273568.Prune29
