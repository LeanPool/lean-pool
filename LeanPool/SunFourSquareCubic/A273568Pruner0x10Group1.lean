/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x10Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group1 : List Cut :=
  r0x10Chunk5 ++ r0x10Chunk6 ++ r0x10Chunk7 ++ r0x10Chunk8 ++ r0x10Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group1Mask : Nat :=
  sunMask% [
    "10302000a1z13/3z13/2010002z55/4z40/4z39/20000200000025800001000000c0000002000030",
    "0041z36/1008z16/240000001z11/840010001000az25/8z68/26000010000040000002000010200",
    "000001z11/8z48/20280540a44200021000000040001480200009004000200800000004z19/61920",
    "0000240040000000001040008z44/208z15/400008001z11/4z79/64800008080000000c2z18/120",
    "08000101z12/8z53/308001000021z26/48002z31/4z20/204z17/8z985/"]

theorem r0x10Group1_checked : removed layer0 (5,2,5) r0x10Group1 = r0x10Group1Mask := by
  simp only [r0x10Group1, removed_append,
    r0x10Chunk5_checked, r0x10Chunk6_checked, r0x10Chunk7_checked, r0x10Chunk8_checked,
    r0x10Chunk9_checked]
  unfold r0x10Group1Mask
  decide +kernel

end Sun273568.Prune17
