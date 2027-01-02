/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x0Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group4 : List Cut :=
  r0x0Chunk20 ++ r0x0Chunk21 ++ r0x0Chunk22 ++ r0x0Chunk23 ++ r0x0Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group4Mask : Nat :=
  sunMask% [
    "20002z48/2z56/2000b600002z12/2cz35/184z75/201092z16/424z12/101z12/12000000080800",
    "a080008z47/8000400008z13/100048z13/4z122/4z10/3000400008002z47/401602z113/2z11/9",
    "z11/201z19/3z22/8z14/c002001z30/2z23/100009000048000002089z41/8z23/2001z19/506z1",
    "2/80000001z14/1z16/1040024000001002001z38/2z16/60200001010008z31/60000300002z20/",
    "1012009z16/1z37/20024z26/1z38/2041z30/8602z3791/"]

theorem r0x0Group4_checked : removed layer0 (0,1,3) r0x0Group4 = r0x0Group4Mask := by
  simp only [r0x0Group4, removed_append,
    r0x0Chunk20_checked, r0x0Chunk21_checked, r0x0Chunk22_checked, r0x0Chunk23_checked,
    r0x0Chunk24_checked]
  unfold r0x0Group4Mask
  decide +kernel

end Sun273568.Prune23
