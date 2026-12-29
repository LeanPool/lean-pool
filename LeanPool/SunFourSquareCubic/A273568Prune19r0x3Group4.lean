/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x3Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group4 : List Cut :=
  r0x3Chunk20 ++ r0x3Chunk21 ++ r0x3Chunk22 ++ r0x3Chunk23 ++ r0x3Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group4Mask : Nat :=
  sunMask% [
    "4000000800000000080402100a0000148z12/200009z12/2a0000804000000362z14/91044000004",
    "0080008z18/5z11/420000000400200020100890600000132z13/80016012002000008z50/404z26",
    "/1000008800800800000200000081a20000236400000000410800010a244008z17/c8001z11/2009",
    "04808z17/249z13/4400000030000900000008z15/980002z15/1818004z14/221002z3357/"]

theorem r0x3Group4_checked : removed layer0 (1,2,4) r0x3Group4 = r0x3Group4Mask := by
  simp only [r0x3Group4, removed_append,
    r0x3Chunk20_checked, r0x3Chunk21_checked, r0x3Chunk22_checked, r0x3Chunk23_checked,
    r0x3Chunk24_checked]
  unfold r0x3Group4Mask
  decide +kernel

end Sun273568.Prune19
