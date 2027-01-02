/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group5 : List Cut :=
  r0x6Chunk25 ++ r0x6Chunk26 ++ r0x6Chunk27 ++ r0x6Chunk28 ++ r0x6Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group5Mask : Nat :=
  sunMask% [
    "20200000160001z30/8z13/3z21/7102008004z38/2z33/8z81/4z44/2z89/a2c280000000044810",
    "00024080000000010a000002000001z15/50404z45/4100000000c08z17/1008z11/208a8z46/8az",
    "37/1500480000400802z62/40040000000002z63/1cz43/1cz12/3002z26/2002z24/88z45/4z18/",
    "4z122/2020000404z46/101000000008z98/4z19/2z44/82a8z14/8028z27/5400404z18/144z23/",
    "124404z20/10010008z11/2z11/808z4602/"]

theorem r0x6Group5_checked : removed layer0 (3,0,1) r0x6Group5 = r0x6Group5Mask := by
  simp only [r0x6Group5, removed_append,
    r0x6Chunk25_checked, r0x6Chunk26_checked, r0x6Chunk27_checked, r0x6Chunk28_checked,
    r0x6Chunk29_checked]
  unfold r0x6Group5Mask
  decide +kernel

end Sun273568.Prune29
