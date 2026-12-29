/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group0 : List Cut :=
  r0x4Chunk0 ++ r0x4Chunk1 ++ r0x4Chunk2 ++ r0x4Chunk3 ++ r0x4Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group0Mask : Nat :=
  sunMask% [
    "484z34/108z11/8z28/50020800000000010cd020000000401610401a000a002000000006840668z",
    "10/10010000030289000000004004001004z23/8227z47/89cz19/13800000000e000188z17/1044",
    "2z44/401108z19/210000000004z23/a48840000000001z15/228080000010420000001a23000c00",
    "0002c1088c0001c600040000088000000"]

theorem r0x4Group0_checked : removed layer0 (2,1,4) r0x4Group0 = r0x4Group0Mask := by
  simp only [r0x4Group0, removed_append,
    r0x4Chunk0_checked, r0x4Chunk1_checked, r0x4Chunk2_checked, r0x4Chunk3_checked,
    r0x4Chunk4_checked]
  unfold r0x4Group0Mask
  decide +kernel

end Sun273568.Prune29
