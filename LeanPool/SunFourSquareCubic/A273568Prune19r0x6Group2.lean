/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x6Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group2 : List Cut :=
  r0x6Chunk10 ++ r0x6Chunk11 ++ r0x6Chunk12 ++ r0x6Chunk13 ++ r0x6Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group2Mask : Nat :=
  sunMask% [
    "c2000026z15/8000000404000002000001z16/400000008z44/804z15/200001z60/80000000cz28",
    "/8z15/800000118z25/4z20/2z11/388000840000c9118z29/1z55/2z22/12z29/1z74/2z79/27z1",
    "4/8z14/10800cc0dz16/6200044040000000870000008003283z67/104z20/4z27/4400000000200",
    "008z19/2348000000001a40000000088014808004005z24/c400001z13/4z23/140000004z17/100",
    "802z11/4000000678z1685/"]

theorem r0x6Group2_checked : removed layer0 (3,0,1) r0x6Group2 = r0x6Group2Mask := by
  simp only [r0x6Group2, removed_append,
    r0x6Chunk10_checked, r0x6Chunk11_checked, r0x6Chunk12_checked, r0x6Chunk13_checked,
    r0x6Chunk14_checked]
  unfold r0x6Group2Mask
  decide +kernel

end Sun273568.Prune19
