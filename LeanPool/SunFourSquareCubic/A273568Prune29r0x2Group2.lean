/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group2 : List Cut :=
  r0x2Chunk10 ++ r0x2Chunk11 ++ r0x2Chunk12 ++ r0x2Chunk13 ++ r0x2Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group2Mask : Nat :=
  sunMask% [
    "80008000000001z12/4000110000200000000801882008800000003z12/300004z22/40400000015",
    "z98/50200c00042z32/20001100014z51/114z14/88z55/4z11/4z32/600201100000005000001z1",
    "2/8610000140000002z11/10004z10/80d2z13/42010004z78/a001018z15/4c020000000004z35/",
    "801z15/448z27/400008z131/8080006928000000050101z10/20a00009000004000008000080000",
    "00014z13/4000002z14/4z14/8008z24/2z49/8z43/c060000000002z2467/"]

theorem r0x2Group2_checked : removed layer0 (1,0,3) r0x2Group2 = r0x2Group2Mask := by
  simp only [r0x2Group2, removed_append,
    r0x2Chunk10_checked, r0x2Chunk11_checked, r0x2Chunk12_checked, r0x2Chunk13_checked,
    r0x2Chunk14_checked]
  unfold r0x2Group2Mask
  decide +kernel

end Sun273568.Prune29
