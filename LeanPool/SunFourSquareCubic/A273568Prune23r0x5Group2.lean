/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x5Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group2 : List Cut :=
  r0x5Chunk10 ++ r0x5Chunk11 ++ r0x5Chunk12 ++ r0x5Chunk13 ++ r0x5Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group2Mask : Nat :=
  sunMask% [
    "10001000004z24/240201100000d0000004z12/1004z33/60041z11/8z32/2080018z10/c01z31/2",
    "042z12/10010800001000200100000001000e0008z26/12042040000008z20/2054e010820000200",
    "002z12/400000420800c10000000010404000000000203z46/6z14/2z27/800000002z16/8800000",
    "0710001044000602z12/4z13/1010001z29/40000000100000040008z20/42544200008800010000",
    "001z14/10908104040040008z13/2102000000004z1125/"]

theorem r0x5Group2_checked : removed layer0 (2,5,5) r0x5Group2 = r0x5Group2Mask := by
  simp only [r0x5Group2, removed_append,
    r0x5Chunk10_checked, r0x5Chunk11_checked, r0x5Chunk12_checked, r0x5Chunk13_checked,
    r0x5Chunk14_checked]
  unfold r0x5Group2Mask
  decide +kernel

end Sun273568.Prune23
