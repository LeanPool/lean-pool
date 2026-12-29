/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x10Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group1 : List Cut :=
  r0x10Chunk5 ++ r0x10Chunk6 ++ r0x10Chunk7 ++ r0x10Chunk8 ++ r0x10Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group1Mask : Nat :=
  sunMask% [
    "c2702800008404z14/88z18/40021z69/4z24/cz14/1514z13/10082c2208581042020000c08z13/",
    "1z10/2z16/40004000000080001024008000000100000a2153600024018000024z21/20410000000",
    "001z37/4z35/20000001z29/1z19/1z119/2z10/1z80/4z16/e08z10/28a31441028002002z40/80",
    "018z11/2006z21/4z25/22000000040004z14/2z15/1418z21/1070000800000002z571/"]

theorem r0x10Group1_checked : removed layer0 (5,2,5) r0x10Group1 = r0x10Group1Mask := by
  simp only [r0x10Group1, removed_append,
    r0x10Chunk5_checked, r0x10Chunk6_checked, r0x10Chunk7_checked, r0x10Chunk8_checked,
    r0x10Chunk9_checked]
  unfold r0x10Group1Mask
  decide +kernel

end Sun273568.Prune19
