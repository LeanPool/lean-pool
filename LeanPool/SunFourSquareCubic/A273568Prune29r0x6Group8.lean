/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group8 : List Cut :=
  r0x6Chunk40 ++ r0x6Chunk41 ++ r0x6Chunk42 ++ r0x6Chunk43 ++ r0x6Chunk44

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group8Mask : Nat :=
  sunMask% [
    "800000002z16/4000428z42/41z20/82020220a020220084404z13/80808800000004004z11/4004",
    "z17/444z10/100000004z20/844z47/11z18/2z24/400040408200000004z32/824z11/140001410",
    "00000000400000828000004100000008z16/508354z10/300006000001010000000808z10/612000",
    "82005400a481b8060610300400160401000320000000001200800000004z30/20084000000001z77",
    "65/"]

theorem r0x6Group8_checked : removed layer0 (3,0,1) r0x6Group8 = r0x6Group8Mask := by
  simp only [r0x6Group8, removed_append,
    r0x6Chunk40_checked, r0x6Chunk41_checked, r0x6Chunk42_checked, r0x6Chunk43_checked,
    r0x6Chunk44_checked]
  unfold r0x6Group8Mask
  decide +kernel

end Sun273568.Prune29
