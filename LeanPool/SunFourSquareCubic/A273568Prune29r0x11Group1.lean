/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group1 : List Cut :=
  r0x11Chunk5 ++ r0x11Chunk6 ++ r0x11Chunk7 ++ r0x11Chunk8 ++ r0x11Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group1Mask : Nat :=
  sunMask% [
    "800050a90808100000000010a100000000050bz28/52000803z13/1z56/a4z29/800000420000000",
    "8z119/100108210019c000000020048cz15/48c00000000118z34/180000000070000cz10/400033",
    "z11/108z70/4c0c000100000008420000002z21/30008z11/10004z10/2z17/84003400000000090",
    "9000014az15/312028z24/1100280c014z14/140504040000002z19/8z874/"]

theorem r0x11Group1_checked : removed layer0 (5,3,3) r0x11Group1 = r0x11Group1Mask := by
  simp only [r0x11Group1, removed_append,
    r0x11Chunk5_checked, r0x11Chunk6_checked, r0x11Chunk7_checked, r0x11Chunk8_checked,
    r0x11Chunk9_checked]
  unfold r0x11Group1Mask
  decide +kernel

end Sun273568.Prune29
