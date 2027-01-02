/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x1Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group3 : List Cut :=
  r0x1Chunk15 ++ r0x1Chunk16 ++ r0x1Chunk17 ++ r0x1Chunk18 ++ r0x1Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group3Mask : Nat :=
  sunMask% [
    "200000020020000000400200021z47/1020000000300000400000004000008081000000000280028",
    "00000084z19/2000000020080010000008042z28/2z10/2000004z21/2z18/2000042z10/1z27/40",
    "10300acz10/1002c000000ade00000200000002000042000000008c02108604280021ez19/100100",
    "0100000008001z16/3120400000012z22/2z14/1z28/902bd88000000068z10/81a4010000000800",
    "02z10/21008069z3313/"]

theorem r0x1Group3_checked : removed layer0 (0,4,4) r0x1Group3 = r0x1Group3Mask := by
  simp only [r0x1Group3, removed_append,
    r0x1Chunk15_checked, r0x1Chunk16_checked, r0x1Chunk17_checked, r0x1Chunk18_checked,
    r0x1Chunk19_checked]
  unfold r0x1Group3Mask
  decide +kernel

end Sun273568.Prune23
