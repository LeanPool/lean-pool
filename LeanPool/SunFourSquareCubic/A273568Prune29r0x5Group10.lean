/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch10
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group10 : List Cut :=
  r0x5Chunk50 ++ r0x5Chunk51 ++ r0x5Chunk52 ++ r0x5Chunk53 ++ r0x5Chunk54

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group10Mask : Nat :=
  sunMask% [
    "8018z25/4000000008z12/88040008z24/4000801z14/80c000030000002z13/11z12/1z19/10000",
    "000004244z12/88000000006115z38/18401800122z10/4002a000002z22/4000103110410810b00",
    "000001500004084z15/10100088b00001000000020000000014z10/8000000001805z17/40400000",
    "00040200001az14/2z19/800000000100000040000010004301800030080020000410010104z12/8",
    "0400003z32/11z21/4z19/2000088z10/11z7362/"]

theorem r0x5Group10_checked : removed layer0 (2,5,5) r0x5Group10 = r0x5Group10Mask := by
  simp only [r0x5Group10, removed_append,
    r0x5Chunk50_checked, r0x5Chunk51_checked, r0x5Chunk52_checked, r0x5Chunk53_checked,
    r0x5Chunk54_checked]
  unfold r0x5Group10Mask
  decide +kernel

end Sun273568.Prune29
