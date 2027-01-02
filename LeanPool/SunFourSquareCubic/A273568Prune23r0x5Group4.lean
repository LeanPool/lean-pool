/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x5Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group4 : List Cut :=
  r0x5Chunk20 ++ r0x5Chunk21 ++ r0x5Chunk22 ++ r0x5Chunk23 ++ r0x5Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group4Mask : Nat :=
  sunMask% [
    "4290c01208040000000242z13/1210004218001829z24/84001004z18/220001z14/10010008z15/",
    "94z25/800000007200019cc0110060488101000000408080081014a400000202z13/131001720001",
    "98c00000000810404400024c200987b0000000003000400c00043d02z12/184z2211/"]

theorem r0x5Group4_checked : removed layer0 (2,5,5) r0x5Group4 = r0x5Group4Mask := by
  simp only [r0x5Group4, removed_append,
    r0x5Chunk20_checked, r0x5Chunk21_checked, r0x5Chunk22_checked, r0x5Chunk23_checked,
    r0x5Chunk24_checked]
  unfold r0x5Group4Mask
  decide +kernel

end Sun273568.Prune23
