/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch9
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group9 : List Cut :=
  r0x10Chunk45

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group9Mask : Nat :=
  sunMask% [
    "2z19/400400001z9739/"]

theorem r0x10Group9_checked : removed layer0 (5,2,5) r0x10Group9 = r0x10Group9Mask := by
  exact r0x10Chunk45_checked

end Sun273568.Prune29
