/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group1 : List Cut :=
  r0x3Chunk5 ++ r0x3Chunk6 ++ r0x3Chunk7 ++ r0x3Chunk8 ++ r0x3Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group1Mask : Nat :=
  sunMask% [
    "1z12/8000020000440181006z15/80000000440000000004z33/2z32/600800002z10/4000000000",
    "4z23/1404010c8000810000000010102z74/2z15/80c8z16/18z38/90002z36/40125820024b04z2",
    "6/400000002z15/860800000000b040000002040020808z28/10211z26/c22z16/20000000110044",
    "z13/8z10/220004z14/202020000000008001z21/4z63/8040208900c4z10/8400000004031z13/3",
    "1z16/8z11/20c402z31/801z1281/"]

theorem r0x3Group1_checked : removed layer0 (1,2,4) r0x3Group1 = r0x3Group1Mask := by
  simp only [r0x3Group1, removed_append,
    r0x3Chunk5_checked, r0x3Chunk6_checked, r0x3Chunk7_checked, r0x3Chunk8_checked,
    r0x3Chunk9_checked]
  unfold r0x3Group1Mask
  decide +kernel

end Sun273568.Prune29
