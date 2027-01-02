/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x9Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group4 : List Cut :=
  r0x9Chunk20 ++ r0x9Chunk21 ++ r0x9Chunk22 ++ r0x9Chunk23 ++ r0x9Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group4Mask : Nat :=
  sunMask% [
    "34149z12/9204040029z34/900000852004800020000000090002000200000000800820000000041",
    "z18/8d0024z10/500800400000100400208008200014022c5z10/84920000042z11/821045004248",
    "009z17/2200004z34/105040000002z21/2000004z65/2z61/20840014z15/42z12/40001z16/81c",
    "108000000e48600084002400b20000052z3477/"]

theorem r0x9Group4_checked : removed layer0 (4,1,2) r0x9Group4 = r0x9Group4Mask := by
  simp only [r0x9Group4, removed_append,
    r0x9Chunk20_checked, r0x9Chunk21_checked, r0x9Chunk22_checked, r0x9Chunk23_checked,
    r0x9Chunk24_checked]
  unfold r0x9Group4Mask
  decide +kernel

end Sun273568.Prune23
