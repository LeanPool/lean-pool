/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch13
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group13 : List Cut :=
  r0x5Chunk65 ++ r0x5Chunk66 ++ r0x5Chunk67 ++ r0x5Chunk68

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group13Mask : Nat :=
  sunMask% [
    "b00000240c48800008000011z19/4z13/8z21/60004000000482400008242002010100800040209z",
    "32/840000000024z25/1000000000104az24/12000000000101000004z13/148z11/10000001z17/",
    "81z17/4000004010041z17/1z31/2z57/80024z16/24z27/1az24/a02z24/8z9227/"]

theorem r0x5Group13_checked : removed layer0 (2,5,5) r0x5Group13 = r0x5Group13Mask := by
  simp only [r0x5Group13, removed_append,
    r0x5Chunk65_checked, r0x5Chunk66_checked, r0x5Chunk67_checked, r0x5Chunk68_checked]
  unfold r0x5Group13Mask
  decide +kernel

end Sun273568.Prune29
