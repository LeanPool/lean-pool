/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x7Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group2 : List Cut :=
  r0x7Chunk10 ++ r0x7Chunk11 ++ r0x7Chunk12 ++ r0x7Chunk13 ++ r0x7Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group2Mask : Nat :=
  sunMask% [
    "24z20/8110002z11/80000001z10/2z17/2z18/b20088000024008z37/88z11/100000004z14/1z6",
    "8/1000008z17/102z15/80400000208z10/40001z23/40082400824z37/9100000008z139/800800",
    "00001c21z14/810000000020040000000068z16/2004z13/1082z38/8z216/10108z18/42z43/100",
    "0000040080000000204z20/28z11/8z11/10000003z55/1800002z31/3000000001z27/2z11/14z2",
    "0/8z33/2z43/14z20/4z47/4z13/280004z29/cz101/101400000000010000001840000002z20/48",
    "004z35/8z10/1008z126/10802z27/5z2442/"]

theorem r0x7Group2_checked : removed layer0 (3,3,5) r0x7Group2 = r0x7Group2Mask := by
  simp only [r0x7Group2, removed_append,
    r0x7Chunk10_checked, r0x7Chunk11_checked, r0x7Chunk12_checked, r0x7Chunk13_checked,
    r0x7Chunk14_checked]
  unfold r0x7Group2Mask
  decide +kernel

end Sun273568.Prune23
