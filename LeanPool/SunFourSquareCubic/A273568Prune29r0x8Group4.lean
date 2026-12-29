/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group4 : List Cut :=
  r0x8Chunk20 ++ r0x8Chunk21 ++ r0x8Chunk22 ++ r0x8Chunk23 ++ r0x8Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group4Mask : Nat :=
  sunMask% [
    "c000000800010084b0084bz32/96000000001400640000000020005z22/14z35/3z12/1z12/10000",
    "8z12/40004z21/802520004z53/4z16/2008z71/c001000a0280000009000000002804z46/c6z17/",
    "118080cz13/100001z26/1z25/8000046021318084c000010000000002001301098z23/980000002",
    "08z11/4z82/2z16/842z10/1044z15/240az36/7880000000022460004z4256/"]

theorem r0x8Group4_checked : removed layer0 (4,0,4) r0x8Group4 = r0x8Group4Mask := by
  simp only [r0x8Group4, removed_append,
    r0x8Chunk20_checked, r0x8Chunk21_checked, r0x8Chunk22_checked, r0x8Chunk23_checked,
    r0x8Chunk24_checked]
  unfold r0x8Group4Mask
  decide +kernel

end Sun273568.Prune29
