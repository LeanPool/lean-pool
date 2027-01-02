/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x8Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group8 : List Cut :=
  r0x8Chunk40

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group8Mask : Nat :=
  sunMask% [
    "64001z15/1z14/1z6168/"]

theorem r0x8Group8_checked : removed layer0 (4,0,4) r0x8Group8 = r0x8Group8Mask := by
  exact r0x8Chunk40_checked

end Sun273568.Prune23
