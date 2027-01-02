/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group1 : List Cut :=
  r0x7Chunk5 ++ r0x7Chunk6 ++ r0x7Chunk7 ++ r0x7Chunk8 ++ r0x7Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group1Mask : Nat :=
  sunMask% [
    "40100104020262z19/49z25/20500000a00062000111900000000020900b00000000040058z29/10",
    "02z40/c0020000000029101004021z24/84z46/802000024000000800002z16/20928z22/42z28/6",
    "z11/800000001z16/100024z17/21200000000010008000001010007094020000002z12/208z14/8",
    "z23/8000081z23/6z19/2z10/405z34/cz16/201004z15/20884z15/4z24/1z11/4z12/1z78/8008",
    "z12/2z17/402a4z16/800008z951/"]

theorem r0x7Group1_checked : removed layer0 (3,3,5) r0x7Group1 = r0x7Group1Mask := by
  simp only [r0x7Group1, removed_append,
    r0x7Chunk5_checked, r0x7Chunk6_checked, r0x7Chunk7_checked, r0x7Chunk8_checked,
    r0x7Chunk9_checked]
  unfold r0x7Group1Mask
  decide +kernel

end Sun273568.Prune29
