/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x2Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group3 : List Cut :=
  r0x2Chunk15 ++ r0x2Chunk16 ++ r0x2Chunk17 ++ r0x2Chunk18 ++ r0x2Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group3Mask : Nat :=
  sunMask% [
    "6d80000074000001a040002b6c0028168540422200248z80/c000000030002z59/8z160/68000144",
    "a2400080002z24/3000000160800c1008321004z15/18z14/4340006800040685z37/81001200008",
    "z64/2000002z17/400102z53/115000420031014000000002019410408090000000094z2753/"]

theorem r0x2Group3_checked : removed layer0 (1,0,3) r0x2Group3 = r0x2Group3Mask := by
  simp only [r0x2Group3, removed_append,
    r0x2Chunk15_checked, r0x2Chunk16_checked, r0x2Chunk17_checked, r0x2Chunk18_checked,
    r0x2Chunk19_checked]
  unfold r0x2Group3Mask
  decide +kernel

end Sun273568.Prune19
