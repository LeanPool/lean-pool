/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x1Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group2 : List Cut :=
  r0x1Chunk10 ++ r0x1Chunk11 ++ r0x1Chunk12 ++ r0x1Chunk13 ++ r0x1Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group2Mask : Nat :=
  sunMask% [
    "4000000204002z17/4z24/802z16/1001004z25/4z16/4040401004000200001z16/8z30/1000000",
    "00010008z51/40000000004z19/14221000040002z19/800000100000000104z11/4000000001001",
    "80000000200c0000000004105000100040000006000300010001086z12/202000000002004420000",
    "00004z10/2000404800000400400000000010848z17/800000024000104140004001000000001000",
    "000008z21/50000000001200000000400002800000cz13/404000000000140400101800000001010",
    "00000200001000000800802z27/4000010000424120001000084000000001z2365/"]

theorem r0x1Group2_checked : removed layer0 (0,4,4) r0x1Group2 = r0x1Group2Mask := by
  simp only [r0x1Group2, removed_append,
    r0x1Chunk10_checked, r0x1Chunk11_checked, r0x1Chunk12_checked, r0x1Chunk13_checked,
    r0x1Chunk14_checked]
  unfold r0x1Group2Mask
  decide +kernel

end Sun273568.Prune19
