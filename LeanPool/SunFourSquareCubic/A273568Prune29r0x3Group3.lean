/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group3 : List Cut :=
  r0x3Chunk15 ++ r0x3Chunk16 ++ r0x3Chunk17 ++ r0x3Chunk18 ++ r0x3Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group3Mask : Nat :=
  sunMask% [
    "92a0000000890001z11/940800000028100000480014800020871811z15/38d028z23/39a1509a45",
    "010822804800200000502842a000005z11/8010000002002z74/1z46/2z91/100880000000810240",
    "01009z27/102z21/200800000000022z21/401z10/20b00002a4z44/100400002240000159000080",
    "0006z36/2z10/208z3114/"]

theorem r0x3Group3_checked : removed layer0 (1,2,4) r0x3Group3 = r0x3Group3Mask := by
  simp only [r0x3Group3, removed_append,
    r0x3Chunk15_checked, r0x3Chunk16_checked, r0x3Chunk17_checked, r0x3Chunk18_checked,
    r0x3Chunk19_checked]
  unfold r0x3Group3Mask
  decide +kernel

end Sun273568.Prune29
