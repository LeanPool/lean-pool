/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x9Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group4 : List Cut :=
  r0x9Chunk20 ++ r0x9Chunk21 ++ r0x9Chunk22 ++ r0x9Chunk23 ++ r0x9Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group4Mask : Nat :=
  sunMask% [
    "80001z11/1bz22/f070022z17/7ez11/8000410d0610353088400000000430180018022z19/8z70/",
    "20000000004001z41/4z39/200040000000008z34/4z11/4z23/2a021a820da10f420808400284z3",
    "6/54z10/11000000014008000000078011c008c000c010000002z24/18e44472z2458/"]

theorem r0x9Group4_checked : removed layer0 (4,1,2) r0x9Group4 = r0x9Group4Mask := by
  simp only [r0x9Group4, removed_append,
    r0x9Chunk20_checked, r0x9Chunk21_checked, r0x9Chunk22_checked, r0x9Chunk23_checked,
    r0x9Chunk24_checked]
  unfold r0x9Group4Mask
  decide +kernel

end Sun273568.Prune19
