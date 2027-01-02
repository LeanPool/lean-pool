/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x7Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group4 : List Cut :=
  r0x7Chunk20 ++ r0x7Chunk21

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group4Mask : Nat :=
  sunMask% [
    "280002008z100/2z16/2z75/10001z10/1z27/11z24/8z10/2000000014044000000104044000000",
    "8000000001090000080000004z64/10a88540000000001z3809/"]

theorem r0x7Group4_checked : removed layer0 (3,3,5) r0x7Group4 = r0x7Group4Mask := by
  simp only [r0x7Group4, removed_append,
    r0x7Chunk20_checked, r0x7Chunk21_checked]
  unfold r0x7Group4Mask
  decide +kernel

end Sun273568.Prune19
