/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x5Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group1 : List Cut :=
  r0x5Chunk5 ++ r0x5Chunk6 ++ r0x5Chunk7 ++ r0x5Chunk8 ++ r0x5Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group1Mask : Nat :=
  sunMask% [
    "800148z14/c01902z32/20211000800008c0000001000000000822100002f1089211500842610080",
    "2124000004z12/1020002z32/2044z11/88z16/80008400000100000001z31/8z25/84000001z14/",
    "4000400000002z12/4z15/108000b000600400000000102008z11/10004000000100000000040000",
    "010015000408100005000040a000910000004400020000001c00000008804z11/301000c0102404z",
    "43/2000002z576/"]

theorem r0x5Group1_checked : removed layer0 (2,5,5) r0x5Group1 = r0x5Group1Mask := by
  simp only [r0x5Group1, removed_append,
    r0x5Chunk5_checked, r0x5Chunk6_checked, r0x5Chunk7_checked, r0x5Chunk8_checked,
    r0x5Chunk9_checked]
  unfold r0x5Group1Mask
  decide +kernel

end Sun273568.Prune19
