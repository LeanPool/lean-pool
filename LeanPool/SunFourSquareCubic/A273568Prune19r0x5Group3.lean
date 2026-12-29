/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x5Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group3 : List Cut :=
  r0x5Chunk15 ++ r0x5Chunk16 ++ r0x5Chunk17 ++ r0x5Chunk18 ++ r0x5Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group3Mask : Nat :=
  sunMask% [
    "cz15/1z46/44z22/4z15/810010001z36/4z47/1z38/4z23/1z22/4z17/21z39/80000008z59/2z1",
    "3/2z23/4z25/1z23/40001z47/402z33/2e00000000038000030049048z10/4z31/2z31/1z10/120",
    "2z10/4z10/4z16/90000000010000000001z13/1z22/1z30/80000000004z19/2000000118z10/14",
    "z11/3z12/4001z11/8z10/462000000282000050000001z23/24400000008493000091000008z23/",
    "1z11/4000004z28/208000000000220041000804z29/2442c00011980048000002z25/108cz1821/"]

theorem r0x5Group3_checked : removed layer0 (2,5,5) r0x5Group3 = r0x5Group3Mask := by
  simp only [r0x5Group3, removed_append,
    r0x5Chunk15_checked, r0x5Chunk16_checked, r0x5Chunk17_checked, r0x5Chunk18_checked,
    r0x5Chunk19_checked]
  unfold r0x5Group3Mask
  decide +kernel

end Sun273568.Prune19
