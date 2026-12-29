/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group4 : List Cut :=
  r0x6Chunk20 ++ r0x6Chunk21 ++ r0x6Chunk22 ++ r0x6Chunk23 ++ r0x6Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group4Mask : Nat :=
  sunMask% [
    "1z24/500840040200000004z22/2z37/6z14/4z30/2z13/10008z13/4z24/1z15/269z11/2z18/83",
    "4810000000520100000100080008z13/1a1000018z40/1424000100040261z18/800800000000010",
    "90000000042002z26/12z10/3z37/4z11/25084211000004z12/4400000008400000000610a10021",
    "0000002z13/24z47/10000001z11/100820000884z18/800008000030000104z11/18001z12/8802",
    "8z11/400000az14/8z17/1z50/4z31/1cz28/1z3890/"]

theorem r0x6Group4_checked : removed layer0 (3,0,1) r0x6Group4 = r0x6Group4Mask := by
  simp only [r0x6Group4, removed_append,
    r0x6Chunk20_checked, r0x6Chunk21_checked, r0x6Chunk22_checked, r0x6Chunk23_checked,
    r0x6Chunk24_checked]
  unfold r0x6Group4Mask
  decide +kernel

end Sun273568.Prune23
