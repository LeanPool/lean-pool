/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x3Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group0 : List Cut :=
  r0x3Chunk0 ++ r0x3Chunk1 ++ r0x3Chunk2 ++ r0x3Chunk3 ++ r0x3Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group0Mask : Nat :=
  sunMask% [
    "24z12/5z16/400800000100000001z10/200000102200510022000000104000448101641000011z1",
    "5/2z37/7z19/10008008z20/2c9z29/3040092240008z12/44z14/40000008100048000420102c80",
    "0000009z14/500000012000100000300008z21/126422c00000180000084z27/409009z14/32z12/",
    "44z21/81002408000000028z30/300008z10/22z125/80000408z16/1z15/1z16/1z52/2z117/408",
    "008z17/"]

theorem r0x3Group0_checked : removed layer0 (1,2,4) r0x3Group0 = r0x3Group0Mask := by
  simp only [r0x3Group0, removed_append,
    r0x3Chunk0_checked, r0x3Chunk1_checked, r0x3Chunk2_checked, r0x3Chunk3_checked,
    r0x3Chunk4_checked]
  unfold r0x3Group0Mask
  decide +kernel

end Sun273568.Prune19
