/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x4Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group1 : List Cut :=
  r0x4Chunk5 ++ r0x4Chunk6 ++ r0x4Chunk7 ++ r0x4Chunk8 ++ r0x4Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group1Mask : Nat :=
  sunMask% [
    "20500022808z14/1000001z24/8400000200001z11/400101400000001004z23/10000081000000c",
    "0400000042004000000004404z12/404010100000080c005z18/800c002000020150000000002401",
    "0020000010040000040080048004z16/20010000200000480008c000000000840000002080000020",
    "4004042004z18/80840102340410100101z11/1z11/12z10/1z46/8z15/1z20/40000100000001z5",
    "7/400000000143z28/84000003z11/8z45/310000000030034z15/40002z10/4z1364/"]

theorem r0x4Group1_checked : removed layer0 (2,1,4) r0x4Group1 = r0x4Group1Mask := by
  simp only [r0x4Group1, removed_append,
    r0x4Chunk5_checked, r0x4Chunk6_checked, r0x4Chunk7_checked, r0x4Chunk8_checked,
    r0x4Chunk9_checked]
  unfold r0x4Group1Mask
  decide +kernel

end Sun273568.Prune23
