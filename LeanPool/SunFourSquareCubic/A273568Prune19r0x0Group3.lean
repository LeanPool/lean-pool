/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x0Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group3 : List Cut :=
  r0x0Chunk15 ++ r0x0Chunk16 ++ r0x0Chunk17 ++ r0x0Chunk18 ++ r0x0Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group3Mask : Nat :=
  sunMask% [
    "400800a8z17/202000100000008088z11/1z22/100000000142a00000016800001z16/50000c1000",
    "001000028z32/1z14/208z14/2z25/2000800000001020500000008z11/150000000420040001000",
    "000008000000402z13/4z39/1z19/8z11/104z67/1z63/100406z10/5000000001300100004z10/2",
    "00001z14/2z11/4410402001z63/1z54/32z11/a0201001z21/4z31/803000000c2200034800031z",
    "11/40000001001z24/8000000820004z122/2z14/8z3152/"]

theorem r0x0Group3_checked : removed layer0 (0,1,3) r0x0Group3 = r0x0Group3Mask := by
  simp only [r0x0Group3, removed_append,
    r0x0Chunk15_checked, r0x0Chunk16_checked, r0x0Chunk17_checked, r0x0Chunk18_checked,
    r0x0Chunk19_checked]
  unfold r0x0Group3Mask
  decide +kernel

end Sun273568.Prune19
