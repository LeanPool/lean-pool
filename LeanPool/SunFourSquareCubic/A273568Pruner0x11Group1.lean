/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x11Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group1 : List Cut :=
  r0x11Chunk5 ++ r0x11Chunk6 ++ r0x11Chunk7 ++ r0x11Chunk8 ++ r0x11Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group1Mask : Nat :=
  sunMask% [
    "e0026008z52/4z66/4080000001z112/4z64/100400000001z42/1418080008z10/102z13/302002",
    "040404z21/20400801004020002z21/404002004010100010000000808z15/a100000008010801z1",
    "0/16001800000000802000040004000010003000382500bz12/6002c018c0310000000004z12/100",
    "000020000000001204z28/8z16/4z17/1400001a6z21/8000000000c0008c500000301z20/1z22/8",
    "00000008z13/8z26/10021002z1422/"]

theorem r0x11Group1_checked : removed layer0 (5,3,3) r0x11Group1 = r0x11Group1Mask := by
  simp only [r0x11Group1, removed_append,
    r0x11Chunk5_checked, r0x11Chunk6_checked, r0x11Chunk7_checked, r0x11Chunk8_checked,
    r0x11Chunk9_checked]
  unfold r0x11Group1Mask
  decide +kernel

end Sun273568.Prune17
