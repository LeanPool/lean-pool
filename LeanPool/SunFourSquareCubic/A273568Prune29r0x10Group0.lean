/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group0 : List Cut :=
  r0x10Chunk0 ++ r0x10Chunk1 ++ r0x10Chunk2 ++ r0x10Chunk3 ++ r0x10Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group0Mask : Nat :=
  sunMask% [
    "4000443z16/80000024z27/c160500010200000005a0004a040004cz16/3428000a0040000040000",
    "00601z19/8z29/800000000044z84/1z72/2z39/200880000000210000000002z19/a10000100210",
    "0006z22/2z55/1z15/4z19/14000400142z23/658z25/8008000008z12/b182400200000c00008c0",
    "000001000025601z15/404z10/5181cz13/8z11/200400000050080000c0e180002z17/"]

theorem r0x10Group0_checked : removed layer0 (5,2,5) r0x10Group0 = r0x10Group0Mask := by
  simp only [r0x10Group0, removed_append,
    r0x10Chunk0_checked, r0x10Chunk1_checked, r0x10Chunk2_checked, r0x10Chunk3_checked,
    r0x10Chunk4_checked]
  unfold r0x10Group0Mask
  decide +kernel

end Sun273568.Prune29
