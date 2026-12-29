/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x5Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group5 : List Cut :=
  r0x5Chunk25 ++ r0x5Chunk26 ++ r0x5Chunk27

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group5Mask : Nat :=
  sunMask% [
    "44100000000804z10/60004000000004z13/4000000200004z23/40000000821000000108z12/220",
    "0010000000002z19/2z38/1z24/4z41/8z25/4100000131900000088000424444220880006864z15",
    "/640000010001008z35/1z10/6z20/81z12/4z3832/"]

theorem r0x5Group5_checked : removed layer0 (2,5,5) r0x5Group5 = r0x5Group5Mask := by
  simp only [r0x5Group5, removed_append,
    r0x5Chunk25_checked, r0x5Chunk26_checked, r0x5Chunk27_checked]
  unfold r0x5Group5Mask
  decide +kernel

end Sun273568.Prune19
