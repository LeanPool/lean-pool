/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x2Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group4 : List Cut :=
  r0x2Chunk20 ++ r0x2Chunk21 ++ r0x2Chunk22

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group4Mask : Nat :=
  sunMask% [
    "20300001z19/c30000002000840014z17/810000002z88/10080000000ba00000000020800000000",
    "802000000008012z12/40001000000008z87/8z90/8z49/1z20/2z18/1290c4000000108z120/8z1",
    "8/1z14/8z43/484z22/3300000260800080005z3465/"]

theorem r0x2Group4_checked : removed layer0 (1,0,3) r0x2Group4 = r0x2Group4Mask := by
  simp only [r0x2Group4, removed_append,
    r0x2Chunk20_checked, r0x2Chunk21_checked, r0x2Chunk22_checked]
  unfold r0x2Group4Mask
  decide +kernel

end Sun273568.Prune19
