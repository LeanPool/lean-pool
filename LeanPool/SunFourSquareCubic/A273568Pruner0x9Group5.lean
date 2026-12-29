/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x9Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group5 : List Cut :=
  r0x9Chunk25

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group5Mask : Nat :=
  sunMask% [
    "2284010008004z10/8z52/4z46/1z24/8z3284/"]

theorem r0x9Group5_checked : removed layer0 (4,1,2) r0x9Group5 = r0x9Group5Mask := by
  exact r0x9Chunk25_checked

end Sun273568.Prune17
