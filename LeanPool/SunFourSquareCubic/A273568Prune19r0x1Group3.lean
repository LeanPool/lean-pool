/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x1Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group3 : List Cut :=
  r0x1Chunk15 ++ r0x1Chunk16 ++ r0x1Chunk17 ++ r0x1Chunk18 ++ r0x1Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group3Mask : Nat :=
  sunMask% [
    "dz27/188000000224080000000201z34/2z18/8z38/2010200000081006z11/40000000002z15/41",
    "2z16/48z24/80000000004008z135/a0000108z10/8z25/8120000c01a004000000009z12/a8z10/",
    "4z21/80000000201000000000200800000004000000004020010008z15/10004z20/8z14/8z31/2z",
    "13/100002z60/49z18/4600000000808028z52/201z12/1z34/10800008z10/80000001z65/2z61/",
    "4008z22/10000809z19/9z32/6000000004048000009000002z10/100001024887z21/4002z3102/"]

theorem r0x1Group3_checked : removed layer0 (0,4,4) r0x1Group3 = r0x1Group3Mask := by
  simp only [r0x1Group3, removed_append,
    r0x1Chunk15_checked, r0x1Chunk16_checked, r0x1Chunk17_checked, r0x1Chunk18_checked,
    r0x1Chunk19_checked]
  unfold r0x1Group3Mask
  decide +kernel

end Sun273568.Prune19
