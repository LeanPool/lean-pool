/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x8Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group1 : List Cut :=
  r0x8Chunk5 ++ r0x8Chunk6 ++ r0x8Chunk7 ++ r0x8Chunk8 ++ r0x8Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group1Mask : Nat :=
  sunMask% [
    "840000001z17/808z26/1z30/8z13/4z34/208z13/4z33/4z21/8640000039000006248z225/3z33",
    "/2z18/4z57/4z10/1800000001c409z10/400c802200004z12/43004002c00010112z12/18006z10",
    "/400108058000000bz22/c02z12/4z56/200000000084010035z10/400a8405z29/88z18/b7z17/8",
    "0000080300080000000020000800b0e02200c00000000018500810002z668/"]

theorem r0x8Group1_checked : removed layer0 (4,0,4) r0x8Group1 = r0x8Group1Mask := by
  simp only [r0x8Group1, removed_append,
    r0x8Chunk5_checked, r0x8Chunk6_checked, r0x8Chunk7_checked, r0x8Chunk8_checked,
    r0x8Chunk9_checked]
  unfold r0x8Group1Mask
  decide +kernel

end Sun273568.Prune23
