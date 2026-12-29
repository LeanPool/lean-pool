/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x7Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group3 : List Cut :=
  r0x7Chunk15 ++ r0x7Chunk16 ++ r0x7Chunk17 ++ r0x7Chunk18 ++ r0x7Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group3Mask : Nat :=
  sunMask% [
    "162000009010003408200000000112410400020300138z45/e0000034z36/2z40/4z29/100000000",
    "1z17/102z23/880018200000020000104z61/8000000008200041z28/400403az13/5c0260000000",
    "320511000000008z77/2z24/64z11/800140400404z11/4080000000018004840000000170000000",
    "01300065244001040000002002401000002z19/142z35/1002z57/8z36/1z24/4z12/10042z2967/"]

theorem r0x7Group3_checked : removed layer0 (3,3,5) r0x7Group3 = r0x7Group3Mask := by
  simp only [r0x7Group3, removed_append,
    r0x7Chunk15_checked, r0x7Chunk16_checked, r0x7Chunk17_checked, r0x7Chunk18_checked,
    r0x7Chunk19_checked]
  unfold r0x7Group3Mask
  decide +kernel

end Sun273568.Prune19
