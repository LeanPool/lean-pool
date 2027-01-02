/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x8Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group6 : List Cut :=
  r0x8Chunk30 ++ r0x8Chunk31 ++ r0x8Chunk32 ++ r0x8Chunk33 ++ r0x8Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group6Mask : Nat :=
  sunMask% [
    "4z27/8z10/4z34/200288z14/4400008z10/a4004404420a24z12/8z13/44008z34/4z29/1086018",
    "00050316200430000b8080222000000149f280f0000101800c183802c0d800000080698c8z18/410",
    "82004z50/81c1580000003040c88z10/az3837/"]

theorem r0x8Group6_checked : removed layer0 (4,0,4) r0x8Group6 = r0x8Group6Mask := by
  simp only [r0x8Group6, removed_append,
    r0x8Chunk30_checked, r0x8Chunk31_checked, r0x8Chunk32_checked, r0x8Chunk33_checked,
    r0x8Chunk34_checked]
  unfold r0x8Group6Mask
  decide +kernel

end Sun273568.Prune19
