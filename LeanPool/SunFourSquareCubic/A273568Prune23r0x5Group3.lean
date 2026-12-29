/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x5Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group3 : List Cut :=
  r0x5Chunk15 ++ r0x5Chunk16 ++ r0x5Chunk17 ++ r0x5Chunk18 ++ r0x5Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group3Mask : Nat :=
  sunMask% [
    "4000000890006400024800090000000c00002z10/200800001z10/4004b24000c100044800248000",
    "9z12/22200000000088000000000770001b9d846000100000000410402z16/400100000408000100",
    "000000500000000264221080800000400040000c000000001z16/202z17/20301140028204008060",
    "20080110008z11/800000001600400000000080000000001000400003z11/10001408z1829/"]

theorem r0x5Group3_checked : removed layer0 (2,5,5) r0x5Group3 = r0x5Group3Mask := by
  simp only [r0x5Group3, removed_append,
    r0x5Chunk15_checked, r0x5Chunk16_checked, r0x5Chunk17_checked, r0x5Chunk18_checked,
    r0x5Chunk19_checked]
  unfold r0x5Group3Mask
  decide +kernel

end Sun273568.Prune23
