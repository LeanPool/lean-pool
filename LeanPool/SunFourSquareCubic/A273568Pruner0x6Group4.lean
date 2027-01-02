/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x6Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group4 : List Cut :=
  r0x6Chunk20

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group4Mask : Nat :=
  sunMask% [
    "910000023400000012z37/1z17/800000004000010004z15/2z15/40800000004z27/314000104z3",
    "265/"]

theorem r0x6Group4_checked : removed layer0 (3,0,1) r0x6Group4 = r0x6Group4Mask := by
  exact r0x6Chunk20_checked

end Sun273568.Prune17
