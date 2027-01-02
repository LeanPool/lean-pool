/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x6Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group1 : List Cut :=
  r0x6Chunk5 ++ r0x6Chunk6 ++ r0x6Chunk7 ++ r0x6Chunk8 ++ r0x6Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group1Mask : Nat :=
  sunMask% [
    "4z12/403000080dz39/1z11/2z61/800002z26/8200000004z13/10a00000088z26/4z40/1000031",
    "2440c88100010480000400000080001z20/1z15/4800000001z14/101019800100ccz18/44z38/51",
    "101z13/20000002000024090000000008004z25/8000001z14/20000001802000000020084110650",
    "02000002320000400000000020000012z10/41198z10/8002z11/8z13/1001000200402488z12/4z",
    "25/8z25/240001z107/1046008z839/"]

theorem r0x6Group1_checked : removed layer0 (3,0,1) r0x6Group1 = r0x6Group1Mask := by
  simp only [r0x6Group1, removed_append,
    r0x6Chunk5_checked, r0x6Chunk6_checked, r0x6Chunk7_checked, r0x6Chunk8_checked,
    r0x6Chunk9_checked]
  unfold r0x6Group1Mask
  decide +kernel

end Sun273568.Prune19
