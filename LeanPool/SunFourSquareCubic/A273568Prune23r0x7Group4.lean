/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x7Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group4 : List Cut :=
  r0x7Chunk20 ++ r0x7Chunk21 ++ r0x7Chunk22 ++ r0x7Chunk23

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group4Mask : Nat :=
  sunMask% [
    "2101z100/5009z26/804800000094z21/4z112/10cz11/30000002001z77/4c4z38/100000000040",
    "0002z27/1000000040001z75/4z14/2010800000001004000008z16/30110c00400020004z21/100",
    "000020000008z59/800004z36/52z28/800000010840244201002z19/6z42/4002001z40/40008z1",
    "7/400080000000001b00000004a823040c0000028811800002z5115/"]

theorem r0x7Group4_checked : removed layer0 (3,3,5) r0x7Group4 = r0x7Group4Mask := by
  simp only [r0x7Group4, removed_append,
    r0x7Chunk20_checked, r0x7Chunk21_checked, r0x7Chunk22_checked, r0x7Chunk23_checked]
  unfold r0x7Group4Mask
  decide +kernel

end Sun273568.Prune23
