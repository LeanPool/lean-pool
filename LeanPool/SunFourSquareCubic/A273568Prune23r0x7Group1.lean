/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x7Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group1 : List Cut :=
  r0x7Chunk5 ++ r0x7Chunk6 ++ r0x7Chunk7 ++ r0x7Chunk8 ++ r0x7Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group1Mask : Nat :=
  sunMask% [
    "100800301004040000024z10/10080000002008z21/100000000011z11/80000000002z67/811428",
    "0a0000000cz24/200c00141000020002014020000000800400a6z23/8z15/480000802000008z13/",
    "8z66/40000100004000000002z104/8z47/cz35/911z16/84400000880022z11/8z150/800008000",
    "08z37/4z22/8z58/2z30/2z19/5000000001z22/2001z11/8z56/91z49/2200008z23/20040001z4",
    "4/40800008000000000cz22/208004z10/400010000201040000200001000309000000004z23/120",
    "08z14/8400002z17/2z1076/"]

theorem r0x7Group1_checked : removed layer0 (3,3,5) r0x7Group1 = r0x7Group1Mask := by
  simp only [r0x7Group1, removed_append,
    r0x7Chunk5_checked, r0x7Chunk6_checked, r0x7Chunk7_checked, r0x7Chunk8_checked,
    r0x7Chunk9_checked]
  unfold r0x7Group1Mask
  decide +kernel

end Sun273568.Prune23
