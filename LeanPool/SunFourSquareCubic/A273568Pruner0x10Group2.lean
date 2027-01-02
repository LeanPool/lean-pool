/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x10Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group2 : List Cut :=
  r0x10Chunk10 ++ r0x10Chunk11 ++ r0x10Chunk12 ++ r0x10Chunk13 ++ r0x10Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group2Mask : Nat :=
  sunMask% [
    "1d16ca4c000340000820829001000040000040000000408000008z15/810020a1000000410000001",
    "0000020000100000004001080800062z73/8z61/800214711280000020200001z26/202000004000",
    "1z107/4z28/2z24/4z13/53000008z18/20900010812z11/58800100000040000a8151194202140a",
    "00030404a008000108z26/1000009000240001000002z1984/"]

theorem r0x10Group2_checked : removed layer0 (5,2,5) r0x10Group2 = r0x10Group2Mask := by
  simp only [r0x10Group2, removed_append,
    r0x10Chunk10_checked, r0x10Chunk11_checked, r0x10Chunk12_checked, r0x10Chunk13_checked,
    r0x10Chunk14_checked]
  unfold r0x10Group2Mask
  decide +kernel

end Sun273568.Prune17
