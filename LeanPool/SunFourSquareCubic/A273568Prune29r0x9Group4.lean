/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group4 : List Cut :=
  r0x9Chunk20 ++ r0x9Chunk21 ++ r0x9Chunk22 ++ r0x9Chunk23 ++ r0x9Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group4Mask : Nat :=
  sunMask% [
    "3041288d22680240922000040404z12/1z21/1821az48/4001z21/50000000020000004018020000",
    "0001036e74z13/92z12/1z16/258826200003102000044040480080000000004002z17/47d048z27",
    "/20804z21/11z22/3z13/20008z61/2019z10/2z32/202z17/2z40/2z36/44z54/2z16/8z135/400",
    "01000080000021008z35/1100400000004z13/1008z4372/"]

theorem r0x9Group4_checked : removed layer0 (4,1,2) r0x9Group4 = r0x9Group4Mask := by
  simp only [r0x9Group4, removed_append,
    r0x9Chunk20_checked, r0x9Chunk21_checked, r0x9Chunk22_checked, r0x9Chunk23_checked,
    r0x9Chunk24_checked]
  unfold r0x9Group4Mask
  decide +kernel

end Sun273568.Prune29
