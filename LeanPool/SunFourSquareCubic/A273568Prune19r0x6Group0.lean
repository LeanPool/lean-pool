/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x6Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group0 : List Cut :=
  r0x6Chunk0 ++ r0x6Chunk1 ++ r0x6Chunk2 ++ r0x6Chunk3 ++ r0x6Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group0Mask : Nat :=
  sunMask% [
    "100000004002z38/208820004z17/12802200050004000000004z16/400012z11/24z11/20882z10",
    "/4z14/22104400800080100000200000000400000402z11/862028z11/300c000400110800001z16",
    "/4000004010000000080002z15/180848082492e0000044000001000000040004z34/2z33/1z10/2",
    "z44/104000000001z21/a1040188z18/48z20/2188z14/8000000000442z30/cz18/1z13/2020004",
    "0000004z23/2z32/5z26/4z20/4z28/860800000040000000100040000000"]

theorem r0x6Group0_checked : removed layer0 (3,0,1) r0x6Group0 = r0x6Group0Mask := by
  simp only [r0x6Group0, removed_append,
    r0x6Chunk0_checked, r0x6Chunk1_checked, r0x6Chunk2_checked, r0x6Chunk3_checked,
    r0x6Chunk4_checked]
  unfold r0x6Group0Mask
  decide +kernel

end Sun273568.Prune19
