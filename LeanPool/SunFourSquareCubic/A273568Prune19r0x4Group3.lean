/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x4Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group3 : List Cut :=
  r0x4Chunk15 ++ r0x4Chunk16 ++ r0x4Chunk17 ++ r0x4Chunk18 ++ r0x4Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group3Mask : Nat :=
  sunMask% [
    "1008z16/1z23/29480000022430046059084000000002188e1a41000810cz52/1030001804000000",
    "00d400000000015028z12/c880000090001z16/800000091220004z14/1480000024001002000000",
    "01z45/4001000008000014220000000001c24z13/41380a6c18000012z54/104z13/4z14/2z90/10",
    "482z57/6064000000048008z31/3z2327/"]

theorem r0x4Group3_checked : removed layer0 (2,1,4) r0x4Group3 = r0x4Group3Mask := by
  simp only [r0x4Group3, removed_append,
    r0x4Chunk15_checked, r0x4Chunk16_checked, r0x4Chunk17_checked, r0x4Chunk18_checked,
    r0x4Chunk19_checked]
  unfold r0x4Group3Mask
  decide +kernel

end Sun273568.Prune19
