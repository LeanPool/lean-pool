/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group6 : List Cut :=
  r0x6Chunk30

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group6Mask : Nat :=
  sunMask% [
    "10408z22/81z15/2z84/4z62/8z41/2z73/2004z25/1z148/cz14/500000008008z18/62z16/48z5",
    "642/"]

theorem r0x6Group6_checked : removed layer0 (3,0,1) r0x6Group6 = r0x6Group6Mask := by
  exact r0x6Chunk30_checked

end Sun273568.Prune23
