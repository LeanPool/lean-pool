/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x7Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group1 : List Cut :=
  r0x7Chunk5 ++ r0x7Chunk6 ++ r0x7Chunk7 ++ r0x7Chunk8 ++ r0x7Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group1Mask : Nat :=
  sunMask% [
    "2801z57/11z18/204201c80800290b2z18/8z18/44z10/2z24/41000000081z17/882z14/2000004",
    "400000002080000002z55/1z73/20004z116/40230061z21/210600048z41/28001z33/8z28/8000",
    "0000110c896400000000110000c0248z27/1z28/2z16/16z15/802z16/c02z10/800803000212102",
    "01860000005z10/500000000016z15/cz65/43045c209021z687/"]

theorem r0x7Group1_checked : removed layer0 (3,3,5) r0x7Group1 = r0x7Group1Mask := by
  simp only [r0x7Group1, removed_append,
    r0x7Chunk5_checked, r0x7Chunk6_checked, r0x7Chunk7_checked, r0x7Chunk8_checked,
    r0x7Chunk9_checked]
  unfold r0x7Group1Mask
  decide +kernel

end Sun273568.Prune19
