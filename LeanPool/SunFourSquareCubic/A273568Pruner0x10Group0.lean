/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x10Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group0 : List Cut :=
  r0x10Chunk0 ++ r0x10Chunk1 ++ r0x10Chunk2 ++ r0x10Chunk3 ++ r0x10Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group0Mask : Nat :=
  sunMask% [
    "400202481201000022000002802z25/4z27/500800080400002z178/2z77/508100000040c000001",
    "00000040000004z66/1z47/1z30/88z26/88z19/81z11/42001z27/2z13/40000450a00801040e85",
    "000102811014000a000001z23/8c0001800000200000000080000000802120000000001800000001",
    "z20/1z56/101az14/1940100c000004082z35/800000000284220000000028017400040080008080",
    "000000003000800000041z12/40000000"]

theorem r0x10Group0_checked : removed layer0 (5,2,5) r0x10Group0 = r0x10Group0Mask := by
  simp only [r0x10Group0, removed_append,
    r0x10Chunk0_checked, r0x10Chunk1_checked, r0x10Chunk2_checked, r0x10Chunk3_checked,
    r0x10Chunk4_checked]
  unfold r0x10Group0Mask
  decide +kernel

end Sun273568.Prune17
