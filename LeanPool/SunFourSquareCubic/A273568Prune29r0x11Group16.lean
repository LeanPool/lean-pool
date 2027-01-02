/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x11Batch16
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group16 : List Cut :=
  r0x11Chunk80 ++ r0x11Chunk81

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group16Mask : Nat :=
  sunMask% [
    "6020008z13/1000004c0da1641da16011004z11/22z12/4202081224040000808z9698/"]

theorem r0x11Group16_checked : removed layer0 (5,3,3) r0x11Group16 = r0x11Group16Mask := by
  simp only [r0x11Group16, removed_append,
    r0x11Chunk80_checked, r0x11Chunk81_checked]
  unfold r0x11Group16Mask
  decide +kernel

end Sun273568.Prune29
