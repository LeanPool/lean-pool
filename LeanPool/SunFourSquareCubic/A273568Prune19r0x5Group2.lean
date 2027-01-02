/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x5Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group2 : List Cut :=
  r0x5Chunk10 ++ r0x5Chunk11 ++ r0x5Chunk12 ++ r0x5Chunk13 ++ r0x5Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group2Mask : Nat :=
  sunMask% [
    "94040000800008z31/2800000088a0000az31/100000004000002z25/10200008022z27/1z25/220",
    "008z33/4000000001000080108z23/4z15/8500080000004z30/800004000004000001z28/490480",
    "008c001002048c400010022000400091000002400044000000004z11/102210221z19/2z11/20400",
    "000418c8188z12/2000058000018z20/2200000042z12/2000080040000000200000001200204891",
    "22z16/88z42/200000000420840000003z1129/"]

theorem r0x5Group2_checked : removed layer0 (2,5,5) r0x5Group2 = r0x5Group2Mask := by
  simp only [r0x5Group2, removed_append,
    r0x5Chunk10_checked, r0x5Chunk11_checked, r0x5Chunk12_checked, r0x5Chunk13_checked,
    r0x5Chunk14_checked]
  unfold r0x5Group2Mask
  decide +kernel

end Sun273568.Prune19
