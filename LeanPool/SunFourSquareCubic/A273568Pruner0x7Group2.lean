/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x7Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group2 : List Cut :=
  r0x7Chunk10 ++ r0x7Chunk11 ++ r0x7Chunk12 ++ r0x7Chunk13 ++ r0x7Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group2Mask : Nat :=
  sunMask% [
    "cz30/2z34/4z23/8z15/400008z27/8z27/1000001200410001202z15/2402105000000000800080",
    "00000408z42/8z28/14a00408000800000041820004c0008400000008z16/209000a048000010000",
    "0012z68/14002z20/88z12/1z11/22cz18/1e00000001801z20/488z12/459048z13/c2028001012",
    "000004000080000008z61/2z19/4z13/1z57/800004z72/2z14/100000000014020082z14/3z15/4",
    "001z160/38z30/2z26/22z11/3z51/2z20/2z46/88z1640/"]

theorem r0x7Group2_checked : removed layer0 (3,3,5) r0x7Group2 = r0x7Group2Mask := by
  simp only [r0x7Group2, removed_append,
    r0x7Chunk10_checked, r0x7Chunk11_checked, r0x7Chunk12_checked, r0x7Chunk13_checked,
    r0x7Chunk14_checked]
  unfold r0x7Group2Mask
  decide +kernel

end Sun273568.Prune17
