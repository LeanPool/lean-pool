/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x4Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group6 : List Cut :=
  r0x4Chunk30

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group6Mask : Nat :=
  sunMask% [
    "400000112080000110000008z4244/"]

theorem r0x4Group6_checked : removed layer0 (2,1,4) r0x4Group6 = r0x4Group6Mask := by
  exact r0x4Chunk30_checked

end Sun273568.Prune19
