/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x3Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group1 : List Cut :=
  r0x3Chunk5 ++ r0x3Chunk6 ++ r0x3Chunk7 ++ r0x3Chunk8 ++ r0x3Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group1Mask : Nat :=
  sunMask% [
    "40400008z14/586400000c12z13/2d902400902z12/42000000001z16/800000000084000000001z",
    "10/2z15/1z67/50dz17/18z14/100000080108c010000020000000010002002004z34/2z13/12000",
    "00800008402z54/411z24/e000c100008000000000100200000204001000000400006z15/8z34/1z",
    "10/4z15/22z11/8802400000010000000080089z13/224z10/900000005z18/a000000001z13/2z2",
    "4/cz46/30010401890080c00890cz915/"]

theorem r0x3Group1_checked : removed layer0 (1,2,4) r0x3Group1 = r0x3Group1Mask := by
  simp only [r0x3Group1, removed_append,
    r0x3Chunk5_checked, r0x3Chunk6_checked, r0x3Chunk7_checked, r0x3Chunk8_checked,
    r0x3Chunk9_checked]
  unfold r0x3Group1Mask
  decide +kernel

end Sun273568.Prune19
