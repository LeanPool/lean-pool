/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group7 : List Cut :=
  r0x7Chunk35 ++ r0x7Chunk36 ++ r0x7Chunk37 ++ r0x7Chunk38 ++ r0x7Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group7Mask : Nat :=
  sunMask% [
    "200bz30/5000000204bz13/2c0000000020004000019z36/8448z43/2a4z12/48009002z32/40000",
    "0003z22/8z27/9z12/2000002z10/2z67/2z17/1000001z30/200000000041100000000089110000",
    "0000888z26/880000000002z11/84b4880e0200000008z14/192464105088z16/1211z10/4200000",
    "280008z37/48a040b2081000000041044800000288204000006412z6356/"]

theorem r0x7Group7_checked : removed layer0 (3,3,5) r0x7Group7 = r0x7Group7Mask := by
  simp only [r0x7Group7, removed_append,
    r0x7Chunk35_checked, r0x7Chunk36_checked, r0x7Chunk37_checked, r0x7Chunk38_checked,
    r0x7Chunk39_checked]
  unfold r0x7Group7Mask
  decide +kernel

end Sun273568.Prune29
