/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x0Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group0 : List Cut :=
  r0x0Chunk0 ++ r0x0Chunk1 ++ r0x0Chunk2 ++ r0x0Chunk3 ++ r0x0Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group0Mask : Nat :=
  sunMask% [
    "1z21/15z19/100a0000080400000000a0000002z25/1z28/1z91/4z129/2z15/8z47/4z36/146404",
    "00021842200000180000004000050000000200000010400000004z20/14008z36/2z23/az14/8z39",
    "/88a002z11/202000008z61/405z10/300040002000000046008z34/a00004z78/14000000002z52",
    "/1z69/1008000008140040000020001140000100001z11/10200000200000040040000004z29/210",
    "000000022004z20/880000000400000014a00008a01800014000020001z10/4008z16/2214100000",
    "05000000"]

theorem r0x0Group0_checked : removed layer0 (0,1,3) r0x0Group0 = r0x0Group0Mask := by
  simp only [r0x0Group0, removed_append,
    r0x0Chunk0_checked, r0x0Chunk1_checked, r0x0Chunk2_checked, r0x0Chunk3_checked,
    r0x0Chunk4_checked]
  unfold r0x0Group0Mask
  decide +kernel

end Sun273568.Prune19
