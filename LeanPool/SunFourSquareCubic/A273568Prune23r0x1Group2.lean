/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x1Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group2 : List Cut :=
  r0x1Chunk10 ++ r0x1Chunk11 ++ r0x1Chunk12 ++ r0x1Chunk13 ++ r0x1Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group2Mask : Nat :=
  sunMask% [
    "d023c06004000041002c0000000588010002000800020200004000000080208z43/108z12/180000",
    "0000200000010308z21/6080000000100c0060000004z10/2z39/2z169/10084z18/21z11/42z24/",
    "4z28/200008z24/210802000000004z152/54z21/100000008z11/104z37/2z10/260000013z22/4",
    "000008z64/9z24/14z11/4z18/410000000004000c8z41/19z14/100000000408z11/4081z15/204",
    "z29/2z13/800008z38/1808408z75/2007z14/80002z14/8z16/100000000022z2003/"]

theorem r0x1Group2_checked : removed layer0 (0,4,4) r0x1Group2 = r0x1Group2Mask := by
  simp only [r0x1Group2, removed_append,
    r0x1Chunk10_checked, r0x1Chunk11_checked, r0x1Chunk12_checked, r0x1Chunk13_checked,
    r0x1Chunk14_checked]
  unfold r0x1Group2Mask
  decide +kernel

end Sun273568.Prune23
