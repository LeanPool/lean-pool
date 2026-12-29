/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x10Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group3 : List Cut :=
  r0x10Chunk15 ++ r0x10Chunk16 ++ r0x10Chunk17 ++ r0x10Chunk18 ++ r0x10Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group3Mask : Nat :=
  sunMask% [
    "400000002202032200000191z17/8000912z14/80000200040604008048000000001004000400120",
    "0000001000011000004z88/f006060100b04z15/3008016010040080000000051088000000020100",
    "00000022z14/209z14/8z13/244000000004z13/202040000a302040000008z39/8z28/1z21/4001",
    "000100010064z12/32z11/8z18/90200000042040000000040800000010080000000100820010000",
    "0000az16/2z19/20100002z61/20cz2189/"]

theorem r0x10Group3_checked : removed layer0 (5,2,5) r0x10Group3 = r0x10Group3Mask := by
  simp only [r0x10Group3, removed_append,
    r0x10Chunk15_checked, r0x10Chunk16_checked, r0x10Chunk17_checked, r0x10Chunk18_checked,
    r0x10Chunk19_checked]
  unfold r0x10Group3Mask
  decide +kernel

end Sun273568.Prune23
