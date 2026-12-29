/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group5 : List Cut :=
  r0x10Chunk25 ++ r0x10Chunk26 ++ r0x10Chunk27 ++ r0x10Chunk28 ++ r0x10Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group5Mask : Nat :=
  sunMask% [
    "16000c22001c2000010200003800008z23/204z32/19004000200000008z25/80000cz18/1800032",
    "2z113/30a00802z11/4200028z78/16z34/6z77/82z55/224z18/12002z20/8008z14/8z38/40000",
    "12028040200834z16/b2dz19/20a1z15/12c4000024a01420000000220005410000000090100002z",
    "12/1z141/11z16/3009z13/200040008z11/8z23/2122000000001z4749/"]

theorem r0x10Group5_checked : removed layer0 (5,2,5) r0x10Group5 = r0x10Group5Mask := by
  simp only [r0x10Group5, removed_append,
    r0x10Chunk25_checked, r0x10Chunk26_checked, r0x10Chunk27_checked, r0x10Chunk28_checked,
    r0x10Chunk29_checked]
  unfold r0x10Group5Mask
  decide +kernel

end Sun273568.Prune29
