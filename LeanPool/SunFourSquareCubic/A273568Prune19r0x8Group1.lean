/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x8Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group1 : List Cut :=
  r0x8Chunk5 ++ r0x8Chunk6 ++ r0x8Chunk7 ++ r0x8Chunk8 ++ r0x8Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group1Mask : Nat :=
  sunMask% [
    "10010000002000420010002000000020040000094200004200408z20/4z22/188z82/80008z14/44",
    "0042002z14/80005300000000c01804000010080004z25/8z43/2z24/2z29/2800008z255/a00000",
    "0000400008z14/482z14/20800000000100000006c0001630000000100002000000008z28/349428",
    "014880050006014a0000001b9400080a6004a00c0750440000020080000011z17/8z29/104z595/"]

theorem r0x8Group1_checked : removed layer0 (4,0,4) r0x8Group1 = r0x8Group1Mask := by
  simp only [r0x8Group1, removed_append,
    r0x8Chunk5_checked, r0x8Chunk6_checked, r0x8Chunk7_checked, r0x8Chunk8_checked,
    r0x8Chunk9_checked]
  unfold r0x8Group1Mask
  decide +kernel

end Sun273568.Prune19
