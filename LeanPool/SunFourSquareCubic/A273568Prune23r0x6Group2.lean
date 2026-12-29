/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group2 : List Cut :=
  r0x6Chunk10 ++ r0x6Chunk11 ++ r0x6Chunk12 ++ r0x6Chunk13 ++ r0x6Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group2Mask : Nat :=
  sunMask% [
    "8z39/100400000004020005000000140830081000084000000110200200000200001000000320008",
    "0000110000040448002400104000000408800000004z12/400000003b4z17/6000168z10/440c400",
    "0004080100811600019z17/4000400006010140004501000000480000000020000010000008z21/3",
    "000040201000008z12/40040081z11/8480000080412120500000004084z10/82000040a00000000",
    "8000000004c0108z1656/"]

theorem r0x6Group2_checked : removed layer0 (3,0,1) r0x6Group2 = r0x6Group2Mask := by
  simp only [r0x6Group2, removed_append,
    r0x6Chunk10_checked, r0x6Chunk11_checked, r0x6Chunk12_checked, r0x6Chunk13_checked,
    r0x6Chunk14_checked]
  unfold r0x6Group2Mask
  decide +kernel

end Sun273568.Prune23
