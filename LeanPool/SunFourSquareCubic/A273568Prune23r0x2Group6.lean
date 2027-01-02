/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x2Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group6 : List Cut :=
  r0x2Chunk30 ++ r0x2Chunk31 ++ r0x2Chunk32 ++ r0x2Chunk33

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group6Mask : Nat :=
  sunMask% [
    "4z42/18322z15/8412008z14/24401180801z38/4z112/8080000000802z13/800008z15/400008z",
    "23/208z46/4z76/2011z85/8z12/8z34/44z28/241z12/1z35/4824001z30/c24400018809z11/20",
    "000000002z130/c018z24/8020002z78/3z15/2z18/208408294z10/128002z14/10002800024z51",
    "08/"]

theorem r0x2Group6_checked : removed layer0 (1,0,3) r0x2Group6 = r0x2Group6Mask := by
  simp only [r0x2Group6, removed_append,
    r0x2Chunk30_checked, r0x2Chunk31_checked, r0x2Chunk32_checked, r0x2Chunk33_checked]
  unfold r0x2Group6Mask
  decide +kernel

end Sun273568.Prune23
