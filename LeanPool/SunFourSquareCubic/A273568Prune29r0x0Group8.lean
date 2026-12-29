/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group8 : List Cut :=
  r0x0Chunk40 ++ r0x0Chunk41 ++ r0x0Chunk42 ++ r0x0Chunk43 ++ r0x0Chunk44

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group8Mask : Nat :=
  sunMask% [
    "1082z21/100108z30/8400cz11/c0000008200000000200081z62/28z20/2z79/1z15/2800041000",
    "00002z12/8z12/80020000400000040000018z77/1002z66/2z36/480004z15/4000820800100000",
    "041z67/4z102/4z35/4191z21/82009808026z20/2200104c00000000880100000002000002002z7",
    "4/4z13/1z55/2z38/2z89/4z68/a08004z13/790a083084004000444002042820850000000400000",
    "08z13/10400008z46/84z77/5100400080004z7701/"]

theorem r0x0Group8_checked : removed layer0 (0,1,3) r0x0Group8 = r0x0Group8Mask := by
  simp only [r0x0Group8, removed_append,
    r0x0Chunk40_checked, r0x0Chunk41_checked, r0x0Chunk42_checked, r0x0Chunk43_checked,
    r0x0Chunk44_checked]
  unfold r0x0Group8Mask
  decide +kernel

end Sun273568.Prune29
