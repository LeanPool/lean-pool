/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x4Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group2 : List Cut :=
  r0x4Chunk10 ++ r0x4Chunk11 ++ r0x4Chunk12 ++ r0x4Chunk13 ++ r0x4Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group2Mask : Nat :=
  sunMask% [
    "4c00082000020888z94/1z16/14000000000400000000806004z53/1c01000000000184z16/448z2",
    "4/240000000040000000002z13/108000c0080000804z14/4z18/48001z11/84a000000200000041",
    "08000010022z10/22128000014800000500000900c04004a200000004944z18/8010002000000000",
    "400000051000088z20/14z22/4003z20/40000000004000002888z19/80004040000088180400000",
    "01000000200000caz35/16600000880000048z2082/"]

theorem r0x4Group2_checked : removed layer0 (2,1,4) r0x4Group2 = r0x4Group2Mask := by
  simp only [r0x4Group2, removed_append,
    r0x4Chunk10_checked, r0x4Chunk11_checked, r0x4Chunk12_checked, r0x4Chunk13_checked,
    r0x4Chunk14_checked]
  unfold r0x4Group2Mask
  decide +kernel

end Sun273568.Prune23
