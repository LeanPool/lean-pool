/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x11Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group1 : List Cut :=
  r0x11Chunk5 ++ r0x11Chunk6 ++ r0x11Chunk7 ++ r0x11Chunk8 ++ r0x11Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group1Mask : Nat :=
  sunMask% [
    "24z24/801402d805a006409701316e0000001b81751cz34/1z12/204108412608a228a0114z11/40",
    "000a0000004z12/82080000041005z14/8004z24/7148000000010000241a000002z67/8z15/c000",
    "000000484z79/1z133/8z13/1z21/208200000104z16/2z28/558z15/ac005802z763/"]

theorem r0x11Group1_checked : removed layer0 (5,3,3) r0x11Group1 = r0x11Group1Mask := by
  simp only [r0x11Group1, removed_append,
    r0x11Chunk5_checked, r0x11Chunk6_checked, r0x11Chunk7_checked, r0x11Chunk8_checked,
    r0x11Chunk9_checked]
  unfold r0x11Group1Mask
  decide +kernel

end Sun273568.Prune19
