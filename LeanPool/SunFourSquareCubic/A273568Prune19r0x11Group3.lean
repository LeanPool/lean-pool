/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x11Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group3 : List Cut :=
  r0x11Chunk15 ++ r0x11Chunk16 ++ r0x11Chunk17 ++ r0x11Chunk18 ++ r0x11Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group3Mask : Nat :=
  sunMask% [
    "2808z14/1z17/48z28/40000000200001z11/1198000021z14/200000000c0014z17/10840003040",
    "0002z17/83z21/41z22/14c80402z28/80030042z14/18z18/8000000000200011z14/2060000000",
    "12400000010004002000004000000048z32/8z37/21008z10/4z32/3000200008z26/cz25/4z21/1",
    "0000008z20/55b800000cb702a5000015b92952dc52z2104/"]

theorem r0x11Group3_checked : removed layer0 (5,3,3) r0x11Group3 = r0x11Group3Mask := by
  simp only [r0x11Group3, removed_append,
    r0x11Chunk15_checked, r0x11Chunk16_checked, r0x11Chunk17_checked, r0x11Chunk18_checked,
    r0x11Chunk19_checked]
  unfold r0x11Group3Mask
  decide +kernel

end Sun273568.Prune19
