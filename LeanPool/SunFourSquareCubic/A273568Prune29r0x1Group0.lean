/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group0 : List Cut :=
  r0x1Chunk0 ++ r0x1Chunk1 ++ r0x1Chunk2 ++ r0x1Chunk3 ++ r0x1Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group0Mask : Nat :=
  sunMask% [
    "410008z15/4z80/82z13/8z45/2z39/1z43/10008001z29/c0440001300808800008z29/98000000",
    "2z86/4000000410008002z27/2z64/40020004z60/10008z20/2z49/804410000441z31/4z18/82z",
    "13/4z22/4z15/180002z15/4182400000800001z13/609z14/20040008410008z17/4z10/20e0008",
    "z20/3z30/20048002424020000201000000001z28/1z13/1z98/8z16/4008z34/80004z54/210009",
    "2004z18/4801z11/4008z11/804z31/1000006080000cz11/18z68/4002z112/"]

theorem r0x1Group0_checked : removed layer0 (0,4,4) r0x1Group0 = r0x1Group0Mask := by
  simp only [r0x1Group0, removed_append,
    r0x1Chunk0_checked, r0x1Chunk1_checked, r0x1Chunk2_checked, r0x1Chunk3_checked,
    r0x1Chunk4_checked]
  unfold r0x1Group0Mask
  decide +kernel

end Sun273568.Prune29
