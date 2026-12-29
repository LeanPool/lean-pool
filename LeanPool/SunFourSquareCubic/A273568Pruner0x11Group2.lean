/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x11Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group2 : List Cut :=
  r0x11Chunk10 ++ r0x11Chunk11 ++ r0x11Chunk12 ++ r0x11Chunk13 ++ r0x11Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group2Mask : Nat :=
  sunMask% [
    "40d02z16/a0d020004z10/4z18/1z13/9000105z12/8z11/2z42/400002800010000004z20/2z22/",
    "1000102z28/4000000002z20/9040000000008000000200000004000008z28/4002z60/8z37/4z13",
    "/2z42/4z11/8z17/8z24/98090040000000002008001a080004z15/141a08001z22/80000000004z",
    "34/8404z18/8z20/100000008z13/11800000000800000002000040246004z16/400002z12/4z22/",
    "4z20/a401z25/8z37/4z44/80001z23/1z66/1z13/4z24/8z30/16001024000000000401z2297/"]

theorem r0x11Group2_checked : removed layer0 (5,3,3) r0x11Group2 = r0x11Group2Mask := by
  simp only [r0x11Group2, removed_append,
    r0x11Chunk10_checked, r0x11Chunk11_checked, r0x11Chunk12_checked, r0x11Chunk13_checked,
    r0x11Chunk14_checked]
  unfold r0x11Group2Mask
  decide +kernel

end Sun273568.Prune17
