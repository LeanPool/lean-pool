/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x3Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group3 : List Cut :=
  r0x3Chunk15 ++ r0x3Chunk16 ++ r0x3Chunk17 ++ r0x3Chunk18 ++ r0x3Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group3Mask : Nat :=
  sunMask% [
    "2000000002840001080003z26/8z96/1z59/1080001z26/2z17/8100008z21/2z21/202z23/88z14",
    "/4000008z67/804z13/1z35/22z20/2z18/1z13/21001200000400000204000000029z17/8z12/20",
    "800040000020005c010094120014z10/12000024c038247060030000080000cz27/e010c000004z2",
    "0/4000001000002z67/1801z15/1002002024z11/800000010034z35/2z51/204z10/408z16/601z",
    "25/102z11/c088104400001z2334/"]

theorem r0x3Group3_checked : removed layer0 (1,2,4) r0x3Group3 = r0x3Group3Mask := by
  simp only [r0x3Group3, removed_append,
    r0x3Chunk15_checked, r0x3Chunk16_checked, r0x3Chunk17_checked, r0x3Chunk18_checked,
    r0x3Chunk19_checked]
  unfold r0x3Group3Mask
  decide +kernel

end Sun273568.Prune19
