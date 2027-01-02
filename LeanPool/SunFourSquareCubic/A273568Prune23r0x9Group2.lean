/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x9Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group2 : List Cut :=
  r0x9Chunk10 ++ r0x9Chunk11 ++ r0x9Chunk12 ++ r0x9Chunk13 ++ r0x9Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group2Mask : Nat :=
  sunMask% [
    "8c452z17/2e0045400220010080008010000002z35/2459z34/448b800001000001cz38/18002z24",
    "/2z83/20001200080004b0001000080984034z23/208z125/2z23/2z10/4z63/aa00800002012500",
    "10009205040000048000010000000200008z28/24z17/401001z18/8z14/10001a02200200c00002",
    "z32/40008z13/400000111z10/2z21/200000008z22/100000200000000080000004z60/22104z21",
    "68/"]

theorem r0x9Group2_checked : removed layer0 (4,1,2) r0x9Group2 = r0x9Group2Mask := by
  simp only [r0x9Group2, removed_append,
    r0x9Chunk10_checked, r0x9Chunk11_checked, r0x9Chunk12_checked, r0x9Chunk13_checked,
    r0x9Chunk14_checked]
  unfold r0x9Group2Mask
  decide +kernel

end Sun273568.Prune23
