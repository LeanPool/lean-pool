/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group0 : List Cut :=
  r0x9Chunk0 ++ r0x9Chunk1 ++ r0x9Chunk2 ++ r0x9Chunk3 ++ r0x9Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group0Mask : Nat :=
  sunMask% [
    "484z28/100000008z17/1000002z18/801z22/72808000000004z23/410000800000800000000200",
    "000a4000000000400000005z10/2104z10/28e58z24/300210000110000001000082014001000000",
    "400008z19/8z18/11061z11/2002z17/8018z14/3080000002300000070200080000100200108048",
    "z15/4088z31/9z12/8011000f4z18/2b240802800082z19/8e01cz28/10068z18/20224z18/8"]

theorem r0x9Group0_checked : removed layer0 (4,1,2) r0x9Group0 = r0x9Group0Mask := by
  simp only [r0x9Group0, removed_append,
    r0x9Chunk0_checked, r0x9Chunk1_checked, r0x9Chunk2_checked, r0x9Chunk3_checked,
    r0x9Chunk4_checked]
  unfold r0x9Group0Mask
  decide +kernel

end Sun273568.Prune29
