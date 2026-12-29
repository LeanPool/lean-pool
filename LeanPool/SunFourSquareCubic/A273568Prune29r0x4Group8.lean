/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group8 : List Cut :=
  r0x4Chunk40 ++ r0x4Chunk41 ++ r0x4Chunk42 ++ r0x4Chunk43 ++ r0x4Chunk44

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group8Mask : Nat :=
  sunMask% [
    "2z10/8z37/2z14/2808z26/1010000008z21/8z30/21920000006008200001000490000000904z10",
    "/200000000e085114c02z127/1z14/304z10/82z28/2z21/20801z15/80209080020908z20/3002z",
    "18/400800010004z130/820048z10/400000000010002000100cz16/40220000000004z14/110000",
    "0004z13/2z22/610044201004000000004z27/88z29/608000044404400000000080000000c21000",
    "002z12/c40390a32z6930/"]

theorem r0x4Group8_checked : removed layer0 (2,1,4) r0x4Group8 = r0x4Group8Mask := by
  simp only [r0x4Group8, removed_append,
    r0x4Chunk40_checked, r0x4Chunk41_checked, r0x4Chunk42_checked, r0x4Chunk43_checked,
    r0x4Chunk44_checked]
  unfold r0x4Group8Mask
  decide +kernel

end Sun273568.Prune29
