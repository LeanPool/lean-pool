/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group8 : List Cut :=
  r0x2Chunk40

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group8Mask : Nat :=
  sunMask% [
    "180cz61/1z22/101804z10/2z15/46c174z20/201z9635/"]

theorem r0x2Group8_checked : removed layer0 (1,0,3) r0x2Group8 = r0x2Group8Mask := by
  exact r0x2Chunk40_checked

end Sun273568.Prune29
