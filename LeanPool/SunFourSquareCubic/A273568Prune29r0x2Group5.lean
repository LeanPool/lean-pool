/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group5 : List Cut :=
  r0x2Chunk25 ++ r0x2Chunk26 ++ r0x2Chunk27 ++ r0x2Chunk28 ++ r0x2Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group5Mask : Nat :=
  sunMask% [
    "1z23/4z51/28000060100040001001400128z23/400000008z57/5001z218/20a000000a0008z32/",
    "4z29/800004800020400d000048000000az50/1000008z18/882100001z13/108z10/4z44/2z15/4",
    "z12/5104z11/400000082000000008000001000008z177/8z40/820014z14/820850000000041000",
    "000002820000000104280000008z31/8z113/4102z18/8z33/820080001001z20/1z10/400100000",
    "02004z30/1100001211cz10/1000980012000009000008a00000000208z11/a003z6203/"]

theorem r0x2Group5_checked : removed layer0 (1,0,3) r0x2Group5 = r0x2Group5Mask := by
  simp only [r0x2Group5, removed_append,
    r0x2Chunk25_checked, r0x2Chunk26_checked, r0x2Chunk27_checked, r0x2Chunk28_checked,
    r0x2Chunk29_checked]
  unfold r0x2Group5Mask
  decide +kernel

end Sun273568.Prune29
