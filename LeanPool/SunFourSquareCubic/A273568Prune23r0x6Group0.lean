/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group0 : List Cut :=
  r0x6Chunk0 ++ r0x6Chunk1 ++ r0x6Chunk2 ++ r0x6Chunk3 ++ r0x6Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group0Mask : Nat :=
  sunMask% [
    "40000000001288000000008804z27/5000043z12/1002z18/2bz10/4z15/41000282200004004000",
    "0008000018z10/81904202200000084904z14/1251z15/844000005100000804z70/24002z12/800",
    "4z12/1z79/4z44/40000000030021000000001008z12/100000002z23/2691c3006000001028z11/",
    "8z15/2z21/2z84/2820000000020800001z33/804z27/4z31/5000810008z11/8z19/10100002z24",
    "8/2z10/1z27/1z50/2z31/32000040000003z36/200"]

theorem r0x6Group0_checked : removed layer0 (3,0,1) r0x6Group0 = r0x6Group0Mask := by
  simp only [r0x6Group0, removed_append,
    r0x6Chunk0_checked, r0x6Chunk1_checked, r0x6Chunk2_checked, r0x6Chunk3_checked,
    r0x6Chunk4_checked]
  unfold r0x6Group0Mask
  decide +kernel

end Sun273568.Prune23
