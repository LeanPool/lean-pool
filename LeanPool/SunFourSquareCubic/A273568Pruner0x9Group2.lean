/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x9Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group2 : List Cut :=
  r0x9Chunk10 ++ r0x9Chunk11 ++ r0x9Chunk12 ++ r0x9Chunk13 ++ r0x9Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group2Mask : Nat :=
  sunMask% [
    "12f40cd2eb780258a00000045100000288000000000220001z19/20000000448010001z10/461202",
    "200c24000000004101000100000020000008z24/8z49/1z13/2a20a3400118200c02001z12/41z20",
    "/1z18/281000004000001000008z75/2z51/2z36/810000000102z54/4z12/4110002000000044z1",
    "0/2z40/9008e408a0080065z16/1z1383/"]

theorem r0x9Group2_checked : removed layer0 (4,1,2) r0x9Group2 = r0x9Group2Mask := by
  simp only [r0x9Group2, removed_append,
    r0x9Chunk10_checked, r0x9Chunk11_checked, r0x9Chunk12_checked, r0x9Chunk13_checked,
    r0x9Chunk14_checked]
  unfold r0x9Group2Mask
  decide +kernel

end Sun273568.Prune17
