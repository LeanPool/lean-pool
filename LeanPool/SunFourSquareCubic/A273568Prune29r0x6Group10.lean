/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Batch10
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group10 : List Cut :=
  r0x6Chunk50 ++ r0x6Chunk51 ++ r0x6Chunk52 ++ r0x6Chunk53

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group10Mask : Nat :=
  sunMask% [
    "480000000002z17/24z18/8z21/61080a1a0080818200103z25/10041z21/286z24/6000400004z1",
    "4/172208z13/1c5411c000000020801004001z13/c10000000002700344z13/38000019005004900",
    "5004200a008z14/1401z23/4z19/2008080004z16/21z9351/"]

theorem r0x6Group10_checked : removed layer0 (3,0,1) r0x6Group10 = r0x6Group10Mask := by
  simp only [r0x6Group10, removed_append,
    r0x6Chunk50_checked, r0x6Chunk51_checked, r0x6Chunk52_checked, r0x6Chunk53_checked]
  unfold r0x6Group10Mask
  decide +kernel

end Sun273568.Prune29
