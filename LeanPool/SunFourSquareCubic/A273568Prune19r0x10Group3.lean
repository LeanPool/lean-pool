/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x10Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group3 : List Cut :=
  r0x10Chunk15 ++ r0x10Chunk16 ++ r0x10Chunk17 ++ r0x10Chunk18 ++ r0x10Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group3Mask : Nat :=
  sunMask% [
    "8000012800000441000000041000020010410000002z161/8400000200001z88/4z40/8000000240",
    "0049248002048z17/e8040000000800800000000048c0003004z10/462z12/100000000c40000013",
    "080000000c48000000040068200000004200000200000000402z24/8z94/1z61/800000200000000",
    "081001007f0800010800403822004102901000044z37/1z27/1z29/1z14/b4440000000901000820",
    "8882z2052/"]

theorem r0x10Group3_checked : removed layer0 (5,2,5) r0x10Group3 = r0x10Group3Mask := by
  simp only [r0x10Group3, removed_append,
    r0x10Chunk15_checked, r0x10Chunk16_checked, r0x10Chunk17_checked, r0x10Chunk18_checked,
    r0x10Chunk19_checked]
  unfold r0x10Group3Mask
  decide +kernel

end Sun273568.Prune19
