/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x5Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group0 : List Cut :=
  r0x5Chunk0 ++ r0x5Chunk1 ++ r0x5Chunk2 ++ r0x5Chunk3 ++ r0x5Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group0Mask : Nat :=
  sunMask% [
    "41z32/8040000001a00000020082b000000000a0022z41/98z13/4200000020668z15/a000004000",
    "000832z25/100080000204000000010402z21/804z19/2z31/200000138z13/54620002z11/30000",
    "10444z14/8400000800010800000000030000000004c00400000010000000044z13/40004z24/58z",
    "22/30200000000900104800048z16/280800000002z22/4202440000004044z20/13z18/62003200",
    "05d42"]

theorem r0x5Group0_checked : removed layer0 (2,5,5) r0x5Group0 = r0x5Group0Mask := by
  simp only [r0x5Group0, removed_append,
    r0x5Chunk0_checked, r0x5Chunk1_checked, r0x5Chunk2_checked, r0x5Chunk3_checked,
    r0x5Chunk4_checked]
  unfold r0x5Group0Mask
  decide +kernel

end Sun273568.Prune23
