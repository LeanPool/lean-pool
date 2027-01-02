/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch11
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group11 : List Cut :=
  r0x7Chunk55

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group11Mask : Nat :=
  sunMask% [
    "208z159/4z9606/"]

theorem r0x7Group11_checked : removed layer0 (3,3,5) r0x7Group11 = r0x7Group11Mask := by
  exact r0x7Chunk55_checked

end Sun273568.Prune29
