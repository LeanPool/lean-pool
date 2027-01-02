/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group7 : List Cut :=
  r0x4Chunk35 ++ r0x4Chunk36 ++ r0x4Chunk37 ++ r0x4Chunk38 ++ r0x4Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group7Mask : Nat :=
  sunMask% [
    "9484219cb4z17/462500048z11/101100240000000048928a42001a002z11/10001082z21/223802",
    "00a008z16/8z14/200900414400000001z16/1000028000000000102z18/400001z21/cz13/10008",
    "630e40800000000080430000101z36/10000200004z54/2202z31/880200000040401z17/484z12/",
    "4z11/4840002z14/1z19/1000448z16/4z50/800000010011z6303/"]

theorem r0x4Group7_checked : removed layer0 (2,1,4) r0x4Group7 = r0x4Group7Mask := by
  simp only [r0x4Group7, removed_append,
    r0x4Chunk35_checked, r0x4Chunk36_checked, r0x4Chunk37_checked, r0x4Chunk38_checked,
    r0x4Chunk39_checked]
  unfold r0x4Group7Mask
  decide +kernel

end Sun273568.Prune29
