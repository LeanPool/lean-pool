/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x3Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group2 : List Cut :=
  r0x3Chunk10 ++ r0x3Chunk11 ++ r0x3Chunk12 ++ r0x3Chunk13 ++ r0x3Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group2Mask : Nat :=
  sunMask% [
    "30220401z11/40000000010000042201100000000198001607804344008z31/4z45/c0880004z12/",
    "4098z13/286000000010800804000300004z11/2z23/20000100000000014080000000404000002z",
    "14/2080004z14/bz23/82008001c004z11/4c8z19/8900000064000121z18/91z14/2600011ac080",
    "d00104z13/2z32/1012z10/4000048z10/23000002408z43/8z24/808z1692/"]

theorem r0x3Group2_checked : removed layer0 (1,2,4) r0x3Group2 = r0x3Group2Mask := by
  simp only [r0x3Group2, removed_append,
    r0x3Chunk10_checked, r0x3Chunk11_checked, r0x3Chunk12_checked, r0x3Chunk13_checked,
    r0x3Chunk14_checked]
  unfold r0x3Group2Mask
  decide +kernel

end Sun273568.Prune19
