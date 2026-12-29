/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x3Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group6 : List Cut :=
  r0x3Chunk30 ++ r0x3Chunk31 ++ r0x3Chunk32 ++ r0x3Chunk33 ++ r0x3Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group6Mask : Nat :=
  sunMask% [
    "22000024z11/82000000160108004000008z15/208z14/1z17/4004000000214z12/8z24/1004000",
    "000002z42/8z14/1z27/200100008z31/112400008001z16/81z32/1z18/88z17/60000200280008",
    "04z14/408000000014z23/2800000000182z11/4z17/102c000000004z10/1z13/9z31/100840000",
    "001c2z24/80001000008z10/1041z23/2z14/880000024000240001800248008000004900019801z",
    "5499/"]

theorem r0x3Group6_checked : removed layer0 (1,2,4) r0x3Group6 = r0x3Group6Mask := by
  simp only [r0x3Group6, removed_append,
    r0x3Chunk30_checked, r0x3Chunk31_checked, r0x3Chunk32_checked, r0x3Chunk33_checked,
    r0x3Chunk34_checked]
  unfold r0x3Group6Mask
  decide +kernel

end Sun273568.Prune23
