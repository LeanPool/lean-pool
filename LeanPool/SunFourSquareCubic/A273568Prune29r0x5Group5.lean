/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group5 : List Cut :=
  r0x5Chunk25 ++ r0x5Chunk26 ++ r0x5Chunk27 ++ r0x5Chunk28 ++ r0x5Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group5Mask : Nat :=
  sunMask% [
    "421000080004z12/2z21/100000011101z12/8000000004000400000002z17/808z31/2010100000",
    "002100014240005000000020002z16/a0000000002z39/20008904000091z24/4500900000002000",
    "0140240000008z53/9041142a090000804z10/92440800000000100402z13/2a1z25/2z12/104000",
    "00000400148002a12000a800000010005z13/c015z10/22420121z13/84000000020000028010000",
    "004000140000029z3573/"]

theorem r0x5Group5_checked : removed layer0 (2,5,5) r0x5Group5 = r0x5Group5Mask := by
  simp only [r0x5Group5, removed_append,
    r0x5Chunk25_checked, r0x5Chunk26_checked, r0x5Chunk27_checked, r0x5Chunk28_checked,
    r0x5Chunk29_checked]
  unfold r0x5Group5Mask
  decide +kernel

end Sun273568.Prune29
