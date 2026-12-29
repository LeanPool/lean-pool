/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x9Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group1 : List Cut :=
  r0x9Chunk5 ++ r0x9Chunk6 ++ r0x9Chunk7 ++ r0x9Chunk8 ++ r0x9Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group1Mask : Nat :=
  sunMask% [
    "420000004000000001181000002z14/4000000000811z10/826z20/2z12/14z10/20000000054z11",
    "/80001z11/14z26/4z128/1z99/401z54/10408800000811z20/8z11/4z45/808z10/40000800000",
    "00080az39/38z17/184000008044z30/280000001z13/800000008z76/8z138/42003z10/2a00328",
    "000000048000000003z16/1000004z35/48020000001000000001z14/4210000000005z22/48z102",
    "/4400009z14/40020000000002z49/380003000000202008z27/1z23/2000008z46/1c02000004z1",
    "1/3c0804z732/"]

theorem r0x9Group1_checked : removed layer0 (4,1,2) r0x9Group1 = r0x9Group1Mask := by
  simp only [r0x9Group1, removed_append,
    r0x9Chunk5_checked, r0x9Chunk6_checked, r0x9Chunk7_checked, r0x9Chunk8_checked,
    r0x9Chunk9_checked]
  unfold r0x9Group1Mask
  decide +kernel

end Sun273568.Prune23
