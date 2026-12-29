/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x9Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group3 : List Cut :=
  r0x9Chunk15 ++ r0x9Chunk16 ++ r0x9Chunk17 ++ r0x9Chunk18 ++ r0x9Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group3Mask : Nat :=
  sunMask% [
    "72200000080000c8890044000004000000461az10/670104818100001801242152000101z12/4580",
    "858480000000a0565a00b051480000402480000000006c26e7002000001401050302400480200400",
    "1008012z18/12z12/8000000202z15/66a000080000001z2203/"]

theorem r0x9Group3_checked : removed layer0 (4,1,2) r0x9Group3 = r0x9Group3Mask := by
  simp only [r0x9Group3, removed_append,
    r0x9Chunk15_checked, r0x9Chunk16_checked, r0x9Chunk17_checked, r0x9Chunk18_checked,
    r0x9Chunk19_checked]
  unfold r0x9Group3Mask
  decide +kernel

end Sun273568.Prune19
