/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x9Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group4 : List Cut :=
  r0x9Chunk20 ++ r0x9Chunk21 ++ r0x9Chunk22 ++ r0x9Chunk23 ++ r0x9Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group4Mask : Nat :=
  sunMask% [
    "20012z56/8z12/44001040000004817000100006000400040004000000000100000088z11/2c0028",
    "1020002083000000010000000018z39/80008z37/440000018z28/10000000001z10/88000440002",
    "z18/cz21/184000800080009010000010012z10/1z45/4z20/8000000200000000121090109z12/1",
    "40000000090088001b200a2000000100480000000001z16/1z10/4z10/8z22/22490140000000008",
    "00002e1018000000000401b24cz2623/"]

theorem r0x9Group4_checked : removed layer0 (4,1,2) r0x9Group4 = r0x9Group4Mask := by
  simp only [r0x9Group4, removed_append,
    r0x9Chunk20_checked, r0x9Chunk21_checked, r0x9Chunk22_checked, r0x9Chunk23_checked,
    r0x9Chunk24_checked]
  unfold r0x9Group4Mask
  decide +kernel

end Sun273568.Prune17
