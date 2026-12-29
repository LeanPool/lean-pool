/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x10Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group5 : List Cut :=
  r0x10Chunk25 ++ r0x10Chunk26

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group5Mask : Nat :=
  sunMask% [
    "2z14/30040000002z54/50az10/142c0001400000020801z19/4z46/1z11/1z15/2z18/4z35/4000",
    "000020az12/200580000000004cz28/4z3916/"]

theorem r0x10Group5_checked : removed layer0 (5,2,5) r0x10Group5 = r0x10Group5Mask := by
  simp only [r0x10Group5, removed_append,
    r0x10Chunk25_checked, r0x10Chunk26_checked]
  unfold r0x10Group5Mask
  decide +kernel

end Sun273568.Prune19
