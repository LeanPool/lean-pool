/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x9Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group0 : List Cut :=
  r0x9Chunk0 ++ r0x9Chunk1 ++ r0x9Chunk2 ++ r0x9Chunk3 ++ r0x9Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group0Mask : Nat :=
  sunMask% [
    "808000000004z63/c4z28/261z18/2888801112402200000408z13/89084ec000040003300009048",
    "2z27/1080001c00d022000882z21/800000000010104z13/404004000001z12/3z15/20020020040",
    "0800000054014419990001332222000884c9808212z23/8z10/400000001z13/8000005004000a00",
    "3200018"]

theorem r0x9Group0_checked : removed layer0 (4,1,2) r0x9Group0 = r0x9Group0Mask := by
  simp only [r0x9Group0, removed_append,
    r0x9Chunk0_checked, r0x9Chunk1_checked, r0x9Chunk2_checked, r0x9Chunk3_checked,
    r0x9Chunk4_checked]
  unfold r0x9Group0Mask
  decide +kernel

end Sun273568.Prune17
