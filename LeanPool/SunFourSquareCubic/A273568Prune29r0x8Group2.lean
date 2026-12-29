/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group2 : List Cut :=
  r0x8Chunk10 ++ r0x8Chunk11 ++ r0x8Chunk12 ++ r0x8Chunk13 ++ r0x8Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group2Mask : Nat :=
  sunMask% [
    "8z132/8002z27/4008z40/403110008z11/301888z37/1018880c44z22/4404400001z13/888z20/",
    "a001z18/800400000000200002z21/440000001z16/820008228z14/5045z27/208a00000001z18/",
    "800800008z14/1004011091z37/2z18/22000010000040001000000020000000140109b440001bz1",
    "2/daz50/4z14/24000002c1a01000280003c880001c800000000204z2367/"]

theorem r0x8Group2_checked : removed layer0 (4,0,4) r0x8Group2 = r0x8Group2Mask := by
  simp only [r0x8Group2, removed_append,
    r0x8Chunk10_checked, r0x8Chunk11_checked, r0x8Chunk12_checked, r0x8Chunk13_checked,
    r0x8Chunk14_checked]
  unfold r0x8Group2Mask
  decide +kernel

end Sun273568.Prune29
