/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group1 : List Cut :=
  r0x4Chunk5 ++ r0x4Chunk6 ++ r0x4Chunk7 ++ r0x4Chunk8 ++ r0x4Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group1Mask : Nat :=
  sunMask% [
    "629000000000220008z11/900008z22/4c6101z13/10024z12/200b1810008z13/6204400c002000",
    "0000003880404z24/40148000000048z34/8000008801000014820000000001208004000000a408z",
    "73/8z34/1400800040080000212400004z10/821z15/840809000000040000000400000b0c000000",
    "02100000007000000808z79/410004z10/1z26/5z92/104z189/1z19/4800002000010808z33/800",
    "00002z31/404z14/4z25/1000008z523/"]

theorem r0x4Group1_checked : removed layer0 (2,1,4) r0x4Group1 = r0x4Group1Mask := by
  simp only [r0x4Group1, removed_append,
    r0x4Chunk5_checked, r0x4Chunk6_checked, r0x4Chunk7_checked, r0x4Chunk8_checked,
    r0x4Chunk9_checked]
  unfold r0x4Group1Mask
  decide +kernel

end Sun273568.Prune29
