/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group1 : List Cut :=
  r0x6Chunk5 ++ r0x6Chunk6 ++ r0x6Chunk7 ++ r0x6Chunk8 ++ r0x6Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group1Mask : Nat :=
  sunMask% [
    "40080a000001z21/6a441z21/8104004000100001200800000156420000900034500000002030100",
    "002020000040080200000020048z38/400az13/4z10/41z34/415551z12/8z30/10000000002008z",
    "19/620c419008z66/1084z19/4z63/18z23/800000000c000008z37/8z54/2z19/1z15/4z40/4000",
    "01002401z18/4000000002z12/80200000000200001z19/180012130400424100929z30/1042z591",
    "/"]

theorem r0x6Group1_checked : removed layer0 (3,0,1) r0x6Group1 = r0x6Group1Mask := by
  simp only [r0x6Group1, removed_append,
    r0x6Chunk5_checked, r0x6Chunk6_checked, r0x6Chunk7_checked, r0x6Chunk8_checked,
    r0x6Chunk9_checked]
  unfold r0x6Group1Mask
  decide +kernel

end Sun273568.Prune29
