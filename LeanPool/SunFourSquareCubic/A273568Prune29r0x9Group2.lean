/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group2 : List Cut :=
  r0x9Chunk10 ++ r0x9Chunk11 ++ r0x9Chunk12 ++ r0x9Chunk13 ++ r0x9Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group2Mask : Nat :=
  sunMask% [
    "1z31/6100ez21/8003800806z20/c0006z17/a00400000801808z158/2z15/4z14/4z45/48308009",
    "8e1z25/432000000001800090410000011c0000040008e007z11/24z179/4z21/5z18/2000002100",
    "126z21/40549cz23/152400002z23/506000830009800020180938008z39/60010000a0000003z12",
    "/60024004001z2307/"]

theorem r0x9Group2_checked : removed layer0 (4,1,2) r0x9Group2 = r0x9Group2Mask := by
  simp only [r0x9Group2, removed_append,
    r0x9Chunk10_checked, r0x9Chunk11_checked, r0x9Chunk12_checked, r0x9Chunk13_checked,
    r0x9Chunk14_checked]
  unfold r0x9Group2Mask
  decide +kernel

end Sun273568.Prune29
