/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x0Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group3 : List Cut :=
  r0x0Chunk15 ++ r0x0Chunk16 ++ r0x0Chunk17 ++ r0x0Chunk18 ++ r0x0Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group3Mask : Nat :=
  sunMask% [
    "181z21/1040008000001z13/583400000712000c008z18/8z17/1002001z20/86003818006z19/10",
    "01c0018z12/10000080408000012002021z30/2008z30/808400001z19/4z13/1010008z20/86003",
    "01801cz19/100300038004z12/80402000000600002802z31/81z35/480002z55/1000008104z63/",
    "2208b4c200000000088041a004000002000025a00004802z3127/"]

theorem r0x0Group3_checked : removed layer0 (0,1,3) r0x0Group3 = r0x0Group3Mask := by
  simp only [r0x0Group3, removed_append,
    r0x0Chunk15_checked, r0x0Chunk16_checked, r0x0Chunk17_checked, r0x0Chunk18_checked,
    r0x0Chunk19_checked]
  unfold r0x0Group3Mask
  decide +kernel

end Sun273568.Prune23
