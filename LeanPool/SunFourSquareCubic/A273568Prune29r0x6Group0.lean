/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group0 : List Cut :=
  r0x6Chunk0 ++ r0x6Chunk1 ++ r0x6Chunk2 ++ r0x6Chunk3 ++ r0x6Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group0Mask : Nat :=
  sunMask% [
    "4a400000480002040000000104004200000000200232z31/464z39/8000024800000006080080410",
    "011004004400028z27/88z28/6004z23/420114800000001008a48z24/1149z22/2z10/149000000",
    "012001200200000001808a2010114400045100004z36/51z12/2044000002z25/105044410088800",
    "2022200011z24/104400000002220000011z13/4400000000100000000"]

theorem r0x6Group0_checked : removed layer0 (3,0,1) r0x6Group0 = r0x6Group0Mask := by
  simp only [r0x6Group0, removed_append,
    r0x6Chunk0_checked, r0x6Chunk1_checked, r0x6Chunk2_checked, r0x6Chunk3_checked,
    r0x6Chunk4_checked]
  unfold r0x6Group0Mask
  decide +kernel

end Sun273568.Prune29
