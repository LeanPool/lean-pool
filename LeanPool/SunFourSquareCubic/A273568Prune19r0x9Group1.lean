/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x9Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group1 : List Cut :=
  r0x9Chunk5 ++ r0x9Chunk6 ++ r0x9Chunk7 ++ r0x9Chunk8 ++ r0x9Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group1Mask : Nat :=
  sunMask% [
    "9c280000003850000061e1c380000cz163/100000040000003z10/100004z62/8880000001210000",
    "0001e40439120a0e0800000000418100000c48z13/81820000800000000045c101c0000040000007",
    "000018241z84/1z15/4z17/12z54/202z13/20408z29/2z35/8z82/4z19/4z81/8z21/8z63/404z2",
    "4/1z10/800006422000438z20/208000030000000001000008z379/"]

theorem r0x9Group1_checked : removed layer0 (4,1,2) r0x9Group1 = r0x9Group1Mask := by
  simp only [r0x9Group1, removed_append,
    r0x9Chunk5_checked, r0x9Chunk6_checked, r0x9Chunk7_checked, r0x9Chunk8_checked,
    r0x9Chunk9_checked]
  unfold r0x9Group1Mask
  decide +kernel

end Sun273568.Prune19
