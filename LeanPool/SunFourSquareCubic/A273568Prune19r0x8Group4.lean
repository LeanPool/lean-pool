/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x8Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group4 : List Cut :=
  r0x8Chunk20 ++ r0x8Chunk21 ++ r0x8Chunk22 ++ r0x8Chunk23 ++ r0x8Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group4Mask : Nat :=
  sunMask% [
    "4000000c0000000002z15/a0c08040102000000e00100040b000420604080000002000000400005d",
    "00080080400010600c431088000002z15/10280000005z16/1z31/11000020000000820400000002",
    "04z29/244000001z12/2120002z45/402040000048z12/100000010000b000280260408705203018",
    "21800014400010008000980c10059800022084z2837/"]

theorem r0x8Group4_checked : removed layer0 (4,0,4) r0x8Group4 = r0x8Group4Mask := by
  simp only [r0x8Group4, removed_append,
    r0x8Chunk20_checked, r0x8Chunk21_checked, r0x8Chunk22_checked, r0x8Chunk23_checked,
    r0x8Chunk24_checked]
  unfold r0x8Group4Mask
  decide +kernel

end Sun273568.Prune19
