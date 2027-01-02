/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x4Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group2 : List Cut :=
  r0x4Chunk10 ++ r0x4Chunk11 ++ r0x4Chunk12 ++ r0x4Chunk13 ++ r0x4Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group2Mask : Nat :=
  sunMask% [
    "844981504001008z17/8000120020000c1z83/1z60/8z45/40802000101000000000280012102100",
    "000004000080000008z11/12420000001z11/14604003000440800000001z13/5210210000000400",
    "000000018281000000001000084061018000c0c0000180810200008z48/18z22/4z13/2z40/28000",
    "000000100000002z66/4z20/20010288000003218z11/68608400023018000000a00c0128z1610/"]

theorem r0x4Group2_checked : removed layer0 (2,1,4) r0x4Group2 = r0x4Group2Mask := by
  simp only [r0x4Group2, removed_append,
    r0x4Chunk10_checked, r0x4Chunk11_checked, r0x4Chunk12_checked, r0x4Chunk13_checked,
    r0x4Chunk14_checked]
  unfold r0x4Group2Mask
  decide +kernel

end Sun273568.Prune19
