/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group0 : List Cut :=
  r0x7Chunk0 ++ r0x7Chunk1 ++ r0x7Chunk2 ++ r0x7Chunk3 ++ r0x7Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group0Mask : Nat :=
  sunMask% [
    "9z21/4z26/24100008z49/80604z10/2z11/1001z14/2z53/800000000104c8940000002204z27/8",
    "40000001000004z37/10703420000000381a1z26/3034281a101a1z19/a1610008z21/8z106/1001",
    "z12/8z44/20000000004z43/1z12/801z18/40000000a04028z46/8820120000000001001z20/402",
    "z14/9z10/104e000000001z10/20000400010000000004200050a0181z14/4030100000000081z15",
    "/2z25/8z17/"]

theorem r0x7Group0_checked : removed layer0 (3,3,5) r0x7Group0 = r0x7Group0Mask := by
  simp only [r0x7Group0, removed_append,
    r0x7Chunk0_checked, r0x7Chunk1_checked, r0x7Chunk2_checked, r0x7Chunk3_checked,
    r0x7Chunk4_checked]
  unfold r0x7Group0Mask
  decide +kernel

end Sun273568.Prune29
