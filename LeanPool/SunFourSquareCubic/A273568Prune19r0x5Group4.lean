/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x5Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group4 : List Cut :=
  r0x5Chunk20 ++ r0x5Chunk21 ++ r0x5Chunk22 ++ r0x5Chunk23 ++ r0x5Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group4Mask : Nat :=
  sunMask% [
    "2z18/4z38/102z12/8z34/8z20/8824000000001z22/2e001c01a20008220000000001004z11/1z1",
    "3/2000004004z15/40000002z24/11z11/1002004800400008z13/8z18/4008503a8908882208a20",
    "00580016z16/1z46/240000000008z34/3210000000048z38/11008022201z10/400000010000000",
    "002z11/200000004z16/4z22/8z11/2z41/4z30/9z14/600000001z23/40880000000100402z14/1",
    "z16/4848z10/1000000000238000000a031z2993/"]

theorem r0x5Group4_checked : removed layer0 (2,5,5) r0x5Group4 = r0x5Group4Mask := by
  simp only [r0x5Group4, removed_append,
    r0x5Chunk20_checked, r0x5Chunk21_checked, r0x5Chunk22_checked, r0x5Chunk23_checked,
    r0x5Chunk24_checked]
  unfold r0x5Group4Mask
  decide +kernel

end Sun273568.Prune19
