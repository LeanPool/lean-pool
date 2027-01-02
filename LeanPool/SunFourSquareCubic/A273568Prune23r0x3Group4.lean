/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x3Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group4 : List Cut :=
  r0x3Chunk20 ++ r0x3Chunk21 ++ r0x3Chunk22 ++ r0x3Chunk23 ++ r0x3Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group4Mask : Nat :=
  sunMask% [
    "108200101a0020000002z13/3c00040000000200000342z22/1a000002080400000002z18/400000",
    "142z14/10012z10/200d400000422z17/44000000408z21/1az42/142z67/4z26/82012102400000",
    "402z15/90240000004z43/12004480000002002z48/4000000001z24/80400001z25/11z12/20d00",
    "008110000006000c1z17/41z12/10002400104000050000009z32/1001z22/48z16/4z82/20248z1",
    "7/12z46/408z17/1z68/1z104/4z35/4z3419/"]

theorem r0x3Group4_checked : removed layer0 (1,2,4) r0x3Group4 = r0x3Group4Mask := by
  simp only [r0x3Group4, removed_append,
    r0x3Chunk20_checked, r0x3Chunk21_checked, r0x3Chunk22_checked, r0x3Chunk23_checked,
    r0x3Chunk24_checked]
  unfold r0x3Group4Mask
  decide +kernel

end Sun273568.Prune23
