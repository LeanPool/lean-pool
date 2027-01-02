/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group0 : List Cut :=
  r0x11Chunk0 ++ r0x11Chunk1 ++ r0x11Chunk2 ++ r0x11Chunk3 ++ r0x11Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group0Mask : Nat :=
  sunMask% [
    "9z27/248000000002z64/2z15/4z66/1204z33/100000002z43/4z20/4z75/1z18/1002140000001",
    "0az32/a00002z61/402004z17/10000000002z37/8z25/10204z19/42z17/8z12/4022z15/480084",
    "00400000800002z11/8z56/8z28/11001008008z17/2z46/1001z12/808z14/2z33/22z58/c84000",
    "00000148z13/4z10/4z12/1z23/3001z16/40000002z36/9z24/1a08z19/1108z11/100000800000",
    "0022141z22/4z34/404z65/80006z64/100000000014z56/480180000001003z13/18z32/8000000",
    "8z69/8088z23/804z26/4z11/"]

theorem r0x11Group0_checked : removed layer0 (5,3,3) r0x11Group0 = r0x11Group0Mask := by
  simp only [r0x11Group0, removed_append,
    r0x11Chunk0_checked, r0x11Chunk1_checked, r0x11Chunk2_checked, r0x11Chunk3_checked,
    r0x11Chunk4_checked]
  unfold r0x11Group0Mask
  decide +kernel

end Sun273568.Prune23
