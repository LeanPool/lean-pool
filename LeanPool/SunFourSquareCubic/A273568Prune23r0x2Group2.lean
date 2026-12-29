/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x2Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group2 : List Cut :=
  r0x2Chunk10 ++ r0x2Chunk11 ++ r0x2Chunk12 ++ r0x2Chunk13 ++ r0x2Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group2Mask : Nat :=
  sunMask% [
    "2z10/4z57/2z23/201000000008z32/8004200400982004000000000418c2080108010000c000002",
    "08610802000000084000820020000018600cz10/28463401z14/301c0300201000000401002042z2",
    "9/18000040000024205412800100020004000830030040098200480000000043052080100000000c",
    "02000213434z11/408001042z17/8z2184/"]

theorem r0x2Group2_checked : removed layer0 (1,0,3) r0x2Group2 = r0x2Group2Mask := by
  simp only [r0x2Group2, removed_append,
    r0x2Chunk10_checked, r0x2Chunk11_checked, r0x2Chunk12_checked, r0x2Chunk13_checked,
    r0x2Chunk14_checked]
  unfold r0x2Group2Mask
  decide +kernel

end Sun273568.Prune23
