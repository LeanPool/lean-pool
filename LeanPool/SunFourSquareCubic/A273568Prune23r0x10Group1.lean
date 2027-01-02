/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x10Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group1 : List Cut :=
  r0x10Chunk5 ++ r0x10Chunk6 ++ r0x10Chunk7 ++ r0x10Chunk8 ++ r0x10Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group1Mask : Nat :=
  sunMask% [
    "4196z11/4196z14/458z15/2c2c000302z23/4516z13/14580000000001160002c00000302000000",
    "04z14/240c280002z10/18z17/8102z27/40004004008202z13/4z19/8001410c050800080000004",
    "11e00000000080200478z15/3c00400772882400001z10/8z16/2z35/5604z25/c880000091z925/"]

theorem r0x10Group1_checked : removed layer0 (5,2,5) r0x10Group1 = r0x10Group1Mask := by
  simp only [r0x10Group1, removed_append,
    r0x10Chunk5_checked, r0x10Chunk6_checked, r0x10Chunk7_checked, r0x10Chunk8_checked,
    r0x10Chunk9_checked]
  unfold r0x10Group1Mask
  decide +kernel

end Sun273568.Prune23
