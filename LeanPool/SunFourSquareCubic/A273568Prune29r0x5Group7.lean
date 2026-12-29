/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group7 : List Cut :=
  r0x5Chunk35 ++ r0x5Chunk36 ++ r0x5Chunk37 ++ r0x5Chunk38 ++ r0x5Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group7Mask : Nat :=
  sunMask% [
    "20002b04100800000041800b290b400000000128d09a000280000000800000900010000900000000",
    "03002881000004z27/104z34/4z36/1014z11/4009810020002z15/4z19/80020002z18/24080000",
    "00002z14/4081000000200280012840001z16/4000000001001z22/4z12/84000000008000000000",
    "2000001z38/cz25/2z30/40000001z10/418000031z73/20002z78/48540001202207204008008z1",
    "8/1000c001z4770/"]

theorem r0x5Group7_checked : removed layer0 (2,5,5) r0x5Group7 = r0x5Group7Mask := by
  simp only [r0x5Group7, removed_append,
    r0x5Chunk35_checked, r0x5Chunk36_checked, r0x5Chunk37_checked, r0x5Chunk38_checked,
    r0x5Chunk39_checked]
  unfold r0x5Group7Mask
  decide +kernel

end Sun273568.Prune29
