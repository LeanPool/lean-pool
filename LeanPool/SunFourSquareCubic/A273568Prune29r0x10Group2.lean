/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group2 : List Cut :=
  r0x10Chunk10 ++ r0x10Chunk11 ++ r0x10Chunk12 ++ r0x10Chunk13 ++ r0x10Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group2Mask : Nat :=
  sunMask% [
    "21000060982z23/40400000002280000000021002028000400000000400044240c98z78/1z173/20",
    "4008z23/a000214000000004288z27/510000080000002z249/1000010000108z16/4z51/50002z2",
    "6/100000025z17/8z51/a0004z11/802z55/dz24/2z16/88808008020dz16/28b4z19/az18/81000",
    "000028z10/180001404z17/812z19/108z22/122z12/8z14/2z15/50002z68/228z14/a080000000",
    "00800001z44/3z15/88z1468/"]

theorem r0x10Group2_checked : removed layer0 (5,2,5) r0x10Group2 = r0x10Group2Mask := by
  simp only [r0x10Group2, removed_append,
    r0x10Chunk10_checked, r0x10Chunk11_checked, r0x10Chunk12_checked, r0x10Chunk13_checked,
    r0x10Chunk14_checked]
  unfold r0x10Group2Mask
  decide +kernel

end Sun273568.Prune29
