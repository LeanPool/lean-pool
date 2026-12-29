/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x7Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group3 : List Cut :=
  r0x7Chunk15 ++ r0x7Chunk16 ++ r0x7Chunk17 ++ r0x7Chunk18 ++ r0x7Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group3Mask : Nat :=
  sunMask% [
    "2008z55/1000az11/a0000000014z15/2z13/56z15/2000001000040010a00160000200008000004",
    "z16/ez43/c0c08z10/8000000001900001z13/404280000004z10/480c000004z11/2z18/1z12/b0",
    "004z20/8z18/94z10/3000000008000804z16/500008802z19/51908z13/c8800000141000220040",
    "48042008z48/4000000010201004z23/409z35/1000000041z21/40800001z17/8z20/8z22/20004",
    "00001z20/2000000014z12/8z14/8z30/30008000000008z11/2z14/4z4196/"]

theorem r0x7Group3_checked : removed layer0 (3,3,5) r0x7Group3 = r0x7Group3Mask := by
  simp only [r0x7Group3, removed_append,
    r0x7Chunk15_checked, r0x7Chunk16_checked, r0x7Chunk17_checked, r0x7Chunk18_checked,
    r0x7Chunk19_checked]
  unfold r0x7Group3Mask
  decide +kernel

end Sun273568.Prune23
