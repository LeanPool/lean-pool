/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x2Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group2 : List Cut :=
  r0x2Chunk10 ++ r0x2Chunk11 ++ r0x2Chunk12 ++ r0x2Chunk13 ++ r0x2Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group2Mask : Nat :=
  sunMask% [
    "2z51/1z51/808z43/8z11/6z22/8z91/2z23/4220000021c000008800007000000200308z21/1cz4",
    "9/6480000000010000000010000001000000001002z78/4z46/80688000000008000000004200000",
    "00a4000000000514800050c220200048000000005z10/7eb800079220070c004001000az16/40200",
    "00210000000004z22/4z31/500000000400020000218100000040000008z2633/"]

theorem r0x2Group2_checked : removed layer0 (1,0,3) r0x2Group2 = r0x2Group2Mask := by
  simp only [r0x2Group2, removed_append,
    r0x2Chunk10_checked, r0x2Chunk11_checked, r0x2Chunk12_checked, r0x2Chunk13_checked,
    r0x2Chunk14_checked]
  unfold r0x2Group2Mask
  decide +kernel

end Sun273568.Prune17
