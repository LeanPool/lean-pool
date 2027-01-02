/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x6Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group0 : List Cut :=
  r0x6Chunk0 ++ r0x6Chunk1 ++ r0x6Chunk2 ++ r0x6Chunk3 ++ r0x6Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group0Mask : Nat :=
  sunMask% [
    "4z31/1z44/1z12/60000000c201000a004z19/6000000040080024z22/3080800021z36/10400101",
    "z15/2z45/600000004z45/4000000001z32/7z10/18200000000404000000000101z24/1z15/1z20",
    "/18z14/2200000068081000201z19/14z11/8z14/3020000000284148z29/3501700az23/8200000",
    "18808001z34/1z38/az18/c101000002000000000100000004z26/105a0851000000140000008000",
    "00001z10/5002z16/18z13/6802801z16/"]

theorem r0x6Group0_checked : removed layer0 (3,0,1) r0x6Group0 = r0x6Group0Mask := by
  simp only [r0x6Group0, removed_append,
    r0x6Chunk0_checked, r0x6Chunk1_checked, r0x6Chunk2_checked, r0x6Chunk3_checked,
    r0x6Chunk4_checked]
  unfold r0x6Group0Mask
  decide +kernel

end Sun273568.Prune17
