/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x8Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group2 : List Cut :=
  r0x8Chunk10 ++ r0x8Chunk11 ++ r0x8Chunk12 ++ r0x8Chunk13 ++ r0x8Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group2Mask : Nat :=
  sunMask% [
    "2z13/4044204458098000001002000000004z10/4z22/4002z37/4000000000800000308z24/842z",
    "40/1000100008004000002z38/1080000401z25/3189108310000000441z13/304z12/10402z19/2",
    "0008z63/52z19/900802z34/2z12/100002z10/2z16/42z13/241000000008200000008z16/40000",
    "000103380012400010000040000000008000000000e12400484z11/22000400000008z121/2z12/4",
    "z18/201800c01z15/401c0a0ez2328/"]

theorem r0x8Group2_checked : removed layer0 (4,0,4) r0x8Group2 = r0x8Group2Mask := by
  simp only [r0x8Group2, removed_append,
    r0x8Chunk10_checked, r0x8Chunk11_checked, r0x8Chunk12_checked, r0x8Chunk13_checked,
    r0x8Chunk14_checked]
  unfold r0x8Group2Mask
  decide +kernel

end Sun273568.Prune17
