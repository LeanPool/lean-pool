/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group3 : List Cut :=
  r0x11Chunk15 ++ r0x11Chunk16 ++ r0x11Chunk17 ++ r0x11Chunk18 ++ r0x11Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group3Mask : Nat :=
  sunMask% [
    "2110008008014404007820008z33/2z15/a11040002z28/211101800000008a00cz22/4006z13/50",
    "18000202000004z12/2000000020000442z20/8002z13/8400204z19/8az14/8400000001452884z",
    "22/c1402z11/1000000008208000008280005z20/20880000000a000001000000002000049200000",
    "8000001z14/2203az28/824000000001800001000100001104000200108z147/19z55/8021000001",
    "z2507/"]

theorem r0x11Group3_checked : removed layer0 (5,3,3) r0x11Group3 = r0x11Group3Mask := by
  simp only [r0x11Group3, removed_append,
    r0x11Chunk15_checked, r0x11Chunk16_checked, r0x11Chunk17_checked, r0x11Chunk18_checked,
    r0x11Chunk19_checked]
  unfold r0x11Group3Mask
  decide +kernel

end Sun273568.Prune29
