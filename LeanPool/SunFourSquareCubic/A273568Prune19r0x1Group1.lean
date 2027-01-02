/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x1Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group1 : List Cut :=
  r0x1Chunk5 ++ r0x1Chunk6 ++ r0x1Chunk7 ++ r0x1Chunk8 ++ r0x1Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group1Mask : Nat :=
  sunMask% [
    "440000002082z13/101z14/2208000001040000000010301000000800102002z18/b030044010008",
    "00000000200080020011288000404z12/8z11/1001z13/c00000000240000000001200006z12/400",
    "02z32/80000008408z101/93z18/12z15/2z49/8208001z138/1c08z10/1904z14/24z10/4z38/22",
    "4z11/2z42/8018001092z18/1204000000004z23/19z16/244008z57/1888z49/404z13/10000000",
    "0701840000000210241000000002z11/2z1360/"]

theorem r0x1Group1_checked : removed layer0 (0,4,4) r0x1Group1 = r0x1Group1Mask := by
  simp only [r0x1Group1, removed_append,
    r0x1Chunk5_checked, r0x1Chunk6_checked, r0x1Chunk7_checked, r0x1Chunk8_checked,
    r0x1Chunk9_checked]
  unfold r0x1Group1Mask
  decide +kernel

end Sun273568.Prune19
