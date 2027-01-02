/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group5 : List Cut :=
  r0x9Chunk25 ++ r0x9Chunk26 ++ r0x9Chunk27 ++ r0x9Chunk28 ++ r0x9Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group5Mask : Nat :=
  sunMask% [
    "2000020200004z48/c4z24/81z43/110002z41/804102z11/3682z29/f412z12/1000a0100012090",
    "120000640880100212020000002z17/84024800000101z15/2012z20/1z21/240040840200080040",
    "412ca50000000005d6b44001000000000cad00000002da810e800120090810e8z5252/"]

theorem r0x9Group5_checked : removed layer0 (4,1,2) r0x9Group5 = r0x9Group5Mask := by
  simp only [r0x9Group5, removed_append,
    r0x9Chunk25_checked, r0x9Chunk26_checked, r0x9Chunk27_checked, r0x9Chunk28_checked,
    r0x9Chunk29_checked]
  unfold r0x9Group5Mask
  decide +kernel

end Sun273568.Prune29
