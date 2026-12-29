/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group2 : List Cut :=
  r0x3Chunk10 ++ r0x3Chunk11 ++ r0x3Chunk12 ++ r0x3Chunk13 ++ r0x3Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group2Mask : Nat :=
  sunMask% [
    "2z59/2z23/14z15/1088200c00000001086z43/2000000001z20/800d50880340ez11/6z43/5708a",
    "8400050800210002z13/200820044z14/10008b08000c204z11/24z16/100042040c100000000200",
    "002z54/100800804z58/104z81/4z42/801402000000000aa1z47/a8400000800210002z62/104z2",
    "0/200000201001z46/40004z87/2200000004310040001008788z2138/"]

theorem r0x3Group2_checked : removed layer0 (1,2,4) r0x3Group2 = r0x3Group2Mask := by
  simp only [r0x3Group2, removed_append,
    r0x3Chunk10_checked, r0x3Chunk11_checked, r0x3Chunk12_checked, r0x3Chunk13_checked,
    r0x3Chunk14_checked]
  unfold r0x3Group2Mask
  decide +kernel

end Sun273568.Prune29
