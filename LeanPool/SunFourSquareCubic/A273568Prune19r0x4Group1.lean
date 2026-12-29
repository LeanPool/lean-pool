/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x4Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group1 : List Cut :=
  r0x4Chunk5 ++ r0x4Chunk6 ++ r0x4Chunk7 ++ r0x4Chunk8 ++ r0x4Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group1Mask : Nat :=
  sunMask% [
    "300c08084z25/24028001082018z18/14000000001z10/40000004z18/814000000444824b830000",
    "200010080000002z10/20510400000001z10/100000002z11/240090200000000040800000800000",
    "0000141z10/41z19/8008z10/51a0000014920000249030024800000528z14/20008000000000800",
    "0004008800000021z11/102z20/2810010000002000e2201280000000100000002z27/4z19/80000",
    "001z65/184z38/4800004z1003/"]

theorem r0x4Group1_checked : removed layer0 (2,1,4) r0x4Group1 = r0x4Group1Mask := by
  simp only [r0x4Group1, removed_append,
    r0x4Chunk5_checked, r0x4Chunk6_checked, r0x4Chunk7_checked, r0x4Chunk8_checked,
    r0x4Chunk9_checked]
  unfold r0x4Group1Mask
  decide +kernel

end Sun273568.Prune19
