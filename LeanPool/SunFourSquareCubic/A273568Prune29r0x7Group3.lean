/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group3 : List Cut :=
  r0x7Chunk15 ++ r0x7Chunk16 ++ r0x7Chunk17 ++ r0x7Chunk18 ++ r0x7Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group3Mask : Nat :=
  sunMask% [
    "20000000030100822030104008z19/b000000002800004200000042400020000004z10/200003200",
    "8902z14/2010008z16/102z13/2004z47/800004z29/8z91/1800012z30/9000024z56/4z15/1004",
    "z34/2z82/1605000000001c0a00a008008140101401z33/2z47/10000080001400004z57/4z19/10",
    "4z83/4z24/22z11/1z16/4z67/100010002004c00c800000006004z13/80190001z17/4z20/2404z",
    "33/1z13/20000400201z41/8z24/1807z2381/"]

theorem r0x7Group3_checked : removed layer0 (3,3,5) r0x7Group3 = r0x7Group3Mask := by
  simp only [r0x7Group3, removed_append,
    r0x7Chunk15_checked, r0x7Chunk16_checked, r0x7Chunk17_checked, r0x7Chunk18_checked,
    r0x7Chunk19_checked]
  unfold r0x7Group3Mask
  decide +kernel

end Sun273568.Prune29
