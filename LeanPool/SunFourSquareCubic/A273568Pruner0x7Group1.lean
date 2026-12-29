/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x7Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group1 : List Cut :=
  r0x7Chunk5 ++ r0x7Chunk6 ++ r0x7Chunk7 ++ r0x7Chunk8 ++ r0x7Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group1Mask : Nat :=
  sunMask% [
    "1004000000200004z54/220004000000001z30/414f010b9z16/160000000040100a480000822000",
    "004400000041000002002z22/200000000081000000002941z19/1000000000100001c900000012z",
    "13/90400800004z13/9z23/2000d4540000804843800020c03824000040185z17/4440002z14/2z2",
    "2/9014000000018z14/8z94/21000008z87/az28/100000000f10010000000002420000004000008",
    "z881/"]

theorem r0x7Group1_checked : removed layer0 (3,3,5) r0x7Group1 = r0x7Group1Mask := by
  simp only [r0x7Group1, removed_append,
    r0x7Chunk5_checked, r0x7Chunk6_checked, r0x7Chunk7_checked, r0x7Chunk8_checked,
    r0x7Chunk9_checked]
  unfold r0x7Group1Mask
  decide +kernel

end Sun273568.Prune17
