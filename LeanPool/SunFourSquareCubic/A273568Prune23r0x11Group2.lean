/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group2 : List Cut :=
  r0x11Chunk10 ++ r0x11Chunk11 ++ r0x11Chunk12 ++ r0x11Chunk13 ++ r0x11Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group2Mask : Nat :=
  sunMask% [
    "300020800801z29/4000000026z30/2001z23/5z14/8c1000005608000090400010000001008z23/",
    "12z20/20c0000001z11/804000840000002z36/4002001000000800004z25/5z20/1az13/8100040",
    "0204z19/20800c000001804800006802020000004000081020010100b000000001z18/4004z17/8z",
    "26/400010002z13/80088z11/100000022z11/4z27/41z26/1200010000011000000400008z14/40",
    "1z38/202z38/1z23/2z50/3f0000003011c044z3058/"]

theorem r0x11Group2_checked : removed layer0 (5,3,3) r0x11Group2 = r0x11Group2Mask := by
  simp only [r0x11Group2, removed_append,
    r0x11Chunk10_checked, r0x11Chunk11_checked, r0x11Chunk12_checked, r0x11Chunk13_checked,
    r0x11Chunk14_checked]
  unfold r0x11Group2Mask
  decide +kernel

end Sun273568.Prune23
