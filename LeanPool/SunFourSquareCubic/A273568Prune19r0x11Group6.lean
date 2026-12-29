/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x11Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group6 : List Cut :=
  r0x11Chunk30 ++ r0x11Chunk31

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group6Mask : Nat :=
  sunMask% [
    "811280409203d80000222z11/242000000b6c06102001z30/4z17/8400004902100010000000008z",
    "4150/"]

theorem r0x11Group6_checked : removed layer0 (5,3,3) r0x11Group6 = r0x11Group6Mask := by
  simp only [r0x11Group6, removed_append,
    r0x11Chunk30_checked, r0x11Chunk31_checked]
  unfold r0x11Group6Mask
  decide +kernel

end Sun273568.Prune19
