/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x2Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group1 : List Cut :=
  r0x2Chunk5 ++ r0x2Chunk6 ++ r0x2Chunk7 ++ r0x2Chunk8 ++ r0x2Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group1Mask : Nat :=
  sunMask% [
    "2z24/2114168000000012240000300200000002z35/21142280000000020002z12/2z63/20c04b00",
    "5410000001000000a482000040200d000000000800000202z12/800500000000028z41/4z12/2024",
    "0000000002800000008z17/12z14/4z12/220c04000001z26/cz15/8z12/4000000448440001z16/",
    "1z10/448z10/10000408z57/2z17/8z87/2z49/1004408110400a010000800000001000010002000",
    "22000005822200010004040000000014z1371/"]

theorem r0x2Group1_checked : removed layer0 (1,0,3) r0x2Group1 = r0x2Group1Mask := by
  simp only [r0x2Group1, removed_append,
    r0x2Chunk5_checked, r0x2Chunk6_checked, r0x2Chunk7_checked, r0x2Chunk8_checked,
    r0x2Chunk9_checked]
  unfold r0x2Group1Mask
  decide +kernel

end Sun273568.Prune23
