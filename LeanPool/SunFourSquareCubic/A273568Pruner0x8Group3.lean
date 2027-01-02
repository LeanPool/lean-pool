/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x8Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group3 : List Cut :=
  r0x8Chunk15

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group3Mask : Nat :=
  sunMask% [
    "2z68/1z74/204z85/500016010000c0a4z3193/"]

theorem r0x8Group3_checked : removed layer0 (4,0,4) r0x8Group3 = r0x8Group3Mask := by
  exact r0x8Chunk15_checked

end Sun273568.Prune17
