/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x0Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group1 : List Cut :=
  r0x0Chunk5 ++ r0x0Chunk6 ++ r0x0Chunk7 ++ r0x0Chunk8 ++ r0x0Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group1Mask : Nat :=
  sunMask% [
    "1000000002z17/4200080070007000200000100008z26/2z78/40000000002200020cz15/2018880",
    "030c06006010000400000808800000004000000004z13/4000000002820040341060100000008400",
    "020202020080012000008z80/4z20/8108z78/1z33/8z38/400000012z53/1z21/4z10/410000022",
    "000004z15/5a02010008404z10/c008502010800408082000001z21/8z11/1001000100004z12/81",
    "z23/511z66/188z18/100202800004z1287/"]

theorem r0x0Group1_checked : removed layer0 (0,1,3) r0x0Group1 = r0x0Group1Mask := by
  simp only [r0x0Group1, removed_append,
    r0x0Chunk5_checked, r0x0Chunk6_checked, r0x0Chunk7_checked, r0x0Chunk8_checked,
    r0x0Chunk9_checked]
  unfold r0x0Group1Mask
  decide +kernel

end Sun273568.Prune19
