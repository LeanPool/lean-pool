/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group1 : List Cut :=
  r0x4Chunk5 ++ r0x4Chunk6 ++ r0x4Chunk7 ++ r0x4Chunk8 ++ r0x4Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group1Mask : Nat :=
  sunMask% [
    "20008001z20/2z58/880000400000019502080148z10/8z25/4z99/400002z11/200106008200000",
    "8000001z13/2z47/24z18/204040000800c00004050000008z11/8000000004z152/4z11/89z11/2",
    "4181004011z11/e8cz20/8081001000800000436881000000000200080000400008z21/4z18/4400",
    "42000cz15/a000002100200000022084410000030a0000400000008000104z22/401004z13/100c0",
    "0a0488000000002108z10/4z1073/"]

theorem r0x4Group1_checked : removed layer0 (2,1,4) r0x4Group1 = r0x4Group1Mask := by
  simp only [r0x4Group1, removed_append,
    r0x4Chunk5_checked, r0x4Chunk6_checked, r0x4Chunk7_checked, r0x4Chunk8_checked,
    r0x4Chunk9_checked]
  unfold r0x4Group1Mask
  decide +kernel

end Sun273568.Prune17
