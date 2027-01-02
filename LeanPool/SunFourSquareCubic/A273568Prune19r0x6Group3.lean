/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x6Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group3 : List Cut :=
  r0x6Chunk15 ++ r0x6Chunk16 ++ r0x6Chunk17 ++ r0x6Chunk18 ++ r0x6Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group3Mask : Nat :=
  sunMask% [
    "2a6c601800000000080000000200021000240000004z11/800121000020000041z22/108z23/8080",
    "02az10/80000000a0000001340000494389438000000010800000007002788000050000000800010",
    "00100080020000004z18/1z13/3208641z10/904400440210001z15/2ce500002000004000009400",
    "000c9z16/1000a00000008c00000000140380032z2713/"]

theorem r0x6Group3_checked : removed layer0 (3,0,1) r0x6Group3 = r0x6Group3Mask := by
  simp only [r0x6Group3, removed_append,
    r0x6Chunk15_checked, r0x6Chunk16_checked, r0x6Chunk17_checked, r0x6Chunk18_checked,
    r0x6Chunk19_checked]
  unfold r0x6Group3Mask
  decide +kernel

end Sun273568.Prune19
