/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch10
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group10 : List Cut :=
  r0x7Chunk50 ++ r0x7Chunk51 ++ r0x7Chunk52 ++ r0x7Chunk53 ++ r0x7Chunk54

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group10Mask : Nat :=
  sunMask% [
    "4z35/102z26/8z94/20008009006z12/8z17/200c0000000010081z28/2z133/4z56/186z11/2z13",
    "/1z14/20008z15/8z44/10140028z20/8z13/1803z25/c00001c4z31/68000000001000a00140000",
    "0001z16/8702z22/58z30/8z17/102102z38/102025400000081452202z33/410a0000091z55/1z3",
    "3/c01021080108000000004z16/2z32/24z11/9003z12/20068z12/2z80/104z41/82z26/10001z2",
    "2/402800000020008z8323/"]

theorem r0x7Group10_checked : removed layer0 (3,3,5) r0x7Group10 = r0x7Group10Mask := by
  simp only [r0x7Group10, removed_append,
    r0x7Chunk50_checked, r0x7Chunk51_checked, r0x7Chunk52_checked, r0x7Chunk53_checked,
    r0x7Chunk54_checked]
  unfold r0x7Group10Mask
  decide +kernel

end Sun273568.Prune29
