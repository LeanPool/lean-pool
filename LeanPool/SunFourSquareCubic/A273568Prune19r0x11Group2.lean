/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x11Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group2 : List Cut :=
  r0x11Chunk10 ++ r0x11Chunk11 ++ r0x11Chunk12 ++ r0x11Chunk13 ++ r0x11Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group2Mask : Nat :=
  sunMask% [
    "96eb7000a05c4110442z14/100008z12/84000001000480000000872100000542000420020000642",
    "21a100004z34/a02800040004z35/23z13/480e430212900010010000000800000000110c8494000",
    "10000000400020421z15/20000042000000004z33/13000000008z38/50000a0200002z70/10008z",
    "49/1z35/2z45/4z14/2z34/1000000000800038z1440/"]

theorem r0x11Group2_checked : removed layer0 (5,3,3) r0x11Group2 = r0x11Group2Mask := by
  simp only [r0x11Group2, removed_append,
    r0x11Chunk10_checked, r0x11Chunk11_checked, r0x11Chunk12_checked, r0x11Chunk13_checked,
    r0x11Chunk14_checked]
  unfold r0x11Group2Mask
  decide +kernel

end Sun273568.Prune19
