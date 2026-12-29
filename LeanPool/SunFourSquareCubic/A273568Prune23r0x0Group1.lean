/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x0Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group1 : List Cut :=
  r0x0Chunk5 ++ r0x0Chunk6 ++ r0x0Chunk7 ++ r0x0Chunk8 ++ r0x0Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group1Mask : Nat :=
  sunMask% [
    "3400082000400000000040001c011000040020081z33/11199450400208000cc2000040320001082",
    "0400000000801000000d00009082400000040024z11/1200000124808050120090900c0800008102",
    "000001z17/8000000dz54/1001z14/9z51/801a300002z11/68z28/142z19/200000000118z14/2z",
    "44/a1200000400900048z29/4z34/108000a2z15/100002z1666/"]

theorem r0x0Group1_checked : removed layer0 (0,1,3) r0x0Group1 = r0x0Group1Mask := by
  simp only [r0x0Group1, removed_append,
    r0x0Chunk5_checked, r0x0Chunk6_checked, r0x0Chunk7_checked, r0x0Chunk8_checked,
    r0x0Chunk9_checked]
  unfold r0x0Group1Mask
  decide +kernel

end Sun273568.Prune23
