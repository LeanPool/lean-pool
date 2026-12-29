/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group4 : List Cut :=
  r0x0Chunk20 ++ r0x0Chunk21 ++ r0x0Chunk22 ++ r0x0Chunk23 ++ r0x0Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group4Mask : Nat :=
  sunMask% [
    "6000060024200404z14/200202z15/1z38/2z38/80001020004z19/88d22z11/11a44z14/691z11/",
    "a044880011z13/c00400080040008008006002z23/800004z26/881840c0000000001348025206z1",
    "17/10004z41/4z87/24420004008z12/8000821z13/428z13/214z28/4001084z15/21z24/1z26/8",
    "00001210000000020000000002000140008028010000400000a0000000601041z4413/"]

theorem r0x0Group4_checked : removed layer0 (0,1,3) r0x0Group4 = r0x0Group4Mask := by
  simp only [r0x0Group4, removed_append,
    r0x0Chunk20_checked, r0x0Chunk21_checked, r0x0Chunk22_checked, r0x0Chunk23_checked,
    r0x0Chunk24_checked]
  unfold r0x0Group4Mask
  decide +kernel

end Sun273568.Prune29
