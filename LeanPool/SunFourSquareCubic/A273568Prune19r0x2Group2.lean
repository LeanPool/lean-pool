/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x2Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group2 : List Cut :=
  r0x2Chunk10 ++ r0x2Chunk11 ++ r0x2Chunk12 ++ r0x2Chunk13 ++ r0x2Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group2Mask : Nat :=
  sunMask% [
    "4c10100298800000200000022z10/8z19/400002220000002z12/2000000000400000008z20/2002",
    "0800000000040000014z10/8410082z13/420az24/1004z15/10080400000002z36/30101z56/300",
    "00000004006z12/18080048c0200100001002z19/2000000000e800010100008001z15/1z13/108z",
    "11/1z38/40a040008z12/2z53/1008z16/2100002004z26/8800000008800000102z12/4az12/112",
    "00900000280000018a4000000540200000a10000003208z2021/"]

theorem r0x2Group2_checked : removed layer0 (1,0,3) r0x2Group2 = r0x2Group2Mask := by
  simp only [r0x2Group2, removed_append,
    r0x2Chunk10_checked, r0x2Chunk11_checked, r0x2Chunk12_checked, r0x2Chunk13_checked,
    r0x2Chunk14_checked]
  unfold r0x2Group2Mask
  decide +kernel

end Sun273568.Prune19
