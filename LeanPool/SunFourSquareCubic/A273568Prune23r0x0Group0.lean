/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x0Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group0 : List Cut :=
  r0x0Chunk0 ++ r0x0Chunk1 ++ r0x0Chunk2 ++ r0x0Chunk3 ++ r0x0Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group0Mask : Nat :=
  sunMask% [
    "2z28/8z109/4z21/801z12/48z13/18z14/40000c00080000200001z123/402080000000041z14/1",
    "z120/81121z15/448z11/1100000000900000004z22/81z23/4008140000008000000008z16/cz17",
    "/1072z26/2z19/40000842008z10/10008z18/2z13/44001000000680002400200004000000088z8",
    "1/2z23/40000000040002002z16/4z10/2z23/4024z11/1000800000008z27/40002z94/30100000",
    "000080000000008z109/404800448z15/12000000a0000008z34/1z63/40080002z24/4008002000",
    "008z93/4018z13/81z61/202z21/20040000080000100000000"]

theorem r0x0Group0_checked : removed layer0 (0,1,3) r0x0Group0 = r0x0Group0Mask := by
  simp only [r0x0Group0, removed_append,
    r0x0Chunk0_checked, r0x0Chunk1_checked, r0x0Chunk2_checked, r0x0Chunk3_checked,
    r0x0Chunk4_checked]
  unfold r0x0Group0Mask
  decide +kernel

end Sun273568.Prune23
