/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x7Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group3 : List Cut :=
  r0x7Chunk15 ++ r0x7Chunk16

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group3Mask : Nat :=
  sunMask% [
    "cz29/2z14/1z79/1z17/1z85/8z12/2z24/440402z13/8000000004z89/2108z13/800b800003800",
    "3z40/210e00000021z11/7z11/8z14/1008004z11/4z2915/"]

theorem r0x7Group3_checked : removed layer0 (3,3,5) r0x7Group3 = r0x7Group3Mask := by
  simp only [r0x7Group3, removed_append,
    r0x7Chunk15_checked, r0x7Chunk16_checked]
  unfold r0x7Group3Mask
  decide +kernel

end Sun273568.Prune17
