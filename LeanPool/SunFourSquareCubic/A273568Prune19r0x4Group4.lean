/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x4Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group4 : List Cut :=
  r0x4Chunk20 ++ r0x4Chunk21 ++ r0x4Chunk22 ++ r0x4Chunk23 ++ r0x4Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group4Mask : Nat :=
  sunMask% [
    "1080c02z50/1z86/600000008z12/9001204z11/1008z10/3z51/18384800000f010209000000008",
    "0440384c0257010000049z24/8z30/8z19/20000008z33/1z11/8z49/2z29/1100024z10/808z33/",
    "1z23/71640870166c902440f0180000002246681b8d810000321c2z2991/"]

theorem r0x4Group4_checked : removed layer0 (2,1,4) r0x4Group4 = r0x4Group4Mask := by
  simp only [r0x4Group4, removed_append,
    r0x4Chunk20_checked, r0x4Chunk21_checked, r0x4Chunk22_checked, r0x4Chunk23_checked,
    r0x4Chunk24_checked]
  unfold r0x4Group4Mask
  decide +kernel

end Sun273568.Prune19
