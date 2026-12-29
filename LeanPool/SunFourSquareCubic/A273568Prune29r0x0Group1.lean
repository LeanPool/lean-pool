/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group1 : List Cut :=
  r0x0Chunk5 ++ r0x0Chunk6 ++ r0x0Chunk7 ++ r0x0Chunk8 ++ r0x0Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group1Mask : Nat :=
  sunMask% [
    "4000002z77/801z44/22280000080010045z17/b100707628f8000002451c0401710az13/7c00000",
    "00042100000040000001e432z56/200000224000000048z13/2z29/400000c0000010000004z76/1",
    "0008z24/4208000006020108z28/21z14/820000018000000c00000001z23/22080000000039081z",
    "12/240002034428c88032z1345/"]

theorem r0x0Group1_checked : removed layer0 (0,1,3) r0x0Group1 = r0x0Group1Mask := by
  simp only [r0x0Group1, removed_append,
    r0x0Chunk5_checked, r0x0Chunk6_checked, r0x0Chunk7_checked, r0x0Chunk8_checked,
    r0x0Chunk9_checked]
  unfold r0x0Group1Mask
  decide +kernel

end Sun273568.Prune29
