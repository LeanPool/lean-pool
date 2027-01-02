/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group7 : List Cut :=
  r0x3Chunk35 ++ r0x3Chunk36 ++ r0x3Chunk37 ++ r0x3Chunk38 ++ r0x3Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group7Mask : Nat :=
  sunMask% [
    "1020210000000400200000004551z24/204410040020001z18/30004z18/8z15/40000000108z54/",
    "104z19/c18000000011z20/400000041000000020000000002z12/100002z80/4z42/1004z11/408",
    "001z37/a00000058000000003000008z110/4z33/402z100/400080001z20/1502z21/a040000040",
    "8000001z45/41z47/200000004000000002z58/9502z12/28z12/281002801020100004z72/106z2",
    "5/2z55/4z135/az45/8z90/8z33/40001z19/4z31/8z66/114z26/20040000000688z18/85z17/4z",
    "13/100001z6947/"]

theorem r0x3Group7_checked : removed layer0 (1,2,4) r0x3Group7 = r0x3Group7Mask := by
  simp only [r0x3Group7, removed_append,
    r0x3Chunk35_checked, r0x3Chunk36_checked, r0x3Chunk37_checked, r0x3Chunk38_checked,
    r0x3Chunk39_checked]
  unfold r0x3Group7Mask
  decide +kernel

end Sun273568.Prune29
