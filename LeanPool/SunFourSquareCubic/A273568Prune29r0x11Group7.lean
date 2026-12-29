/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group7 : List Cut :=
  r0x11Chunk35 ++ r0x11Chunk36 ++ r0x11Chunk37 ++ r0x11Chunk38 ++ r0x11Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group7Mask : Nat :=
  sunMask% [
    "c00008z10/e2200000416011z13/20106004z26/2z11/58448z12/40000440200000000019408000",
    "026902040000000040000940800200000201z29/1a004000010000000880000000010020000820c4",
    "00000008z15/4z26/8b0100000000800240010088z12/7808cz10/8000e020002040c60198000000",
    "0004z28/1z18/2z16/a264z10/48020c330000091z5683/"]

theorem r0x11Group7_checked : removed layer0 (5,3,3) r0x11Group7 = r0x11Group7Mask := by
  simp only [r0x11Group7, removed_append,
    r0x11Chunk35_checked, r0x11Chunk36_checked, r0x11Chunk37_checked, r0x11Chunk38_checked,
    r0x11Chunk39_checked]
  unfold r0x11Group7Mask
  decide +kernel

end Sun273568.Prune29
