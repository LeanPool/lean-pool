/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group3 : List Cut :=
  r0x1Chunk15 ++ r0x1Chunk16 ++ r0x1Chunk17 ++ r0x1Chunk18 ++ r0x1Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group3Mask : Nat :=
  sunMask% [
    "200001002000004109040002000001z43/1010000000002020000400800000022z10/34800000a10",
    "00880006z20/81z28/401z24/2000002z30/4z27/8z10/8z10/900400100102z15/15800000042z1",
    "7/1802000020000100060140010814z21/4805z12/120140094000000201400000a0500005278014",
    "0002e8000018000084z26/204040004001z28/2z33/2z19/4z17/560068z12/800000022000002z1",
    "2/6z5255/"]

theorem r0x1Group3_checked : removed layer0 (0,4,4) r0x1Group3 = r0x1Group3Mask := by
  simp only [r0x1Group3, removed_append,
    r0x1Chunk15_checked, r0x1Chunk16_checked, r0x1Chunk17_checked, r0x1Chunk18_checked,
    r0x1Chunk19_checked]
  unfold r0x1Group3Mask
  decide +kernel

end Sun273568.Prune29
