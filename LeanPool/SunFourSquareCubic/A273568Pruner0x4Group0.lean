/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x4Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group0 : List Cut :=
  r0x4Chunk0 ++ r0x4Chunk1 ++ r0x4Chunk2 ++ r0x4Chunk3 ++ r0x4Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group0Mask : Nat :=
  sunMask% [
    "8z10/400400000002z16/10420000008c22000000000102000200000054081000000001001000a00",
    "1002z10/az12/210842000000004z15/601z13/4z95/2000022z13/2200000000cz13/1000000840",
    "0004000002z10/21z38/2000000cz11/12z18/1z29/2z79/8020004000000122000084800000408z",
    "35/28z38/2001040001000000a0000004000002z17/81z18/2z20/8z106/213z13/4404cz10/6000",
    "4z12/42z18/800004z11/48100447z10/4cc00000124z74/4z10/8z20/800000100"]

theorem r0x4Group0_checked : removed layer0 (2,1,4) r0x4Group0 = r0x4Group0Mask := by
  simp only [r0x4Group0, removed_append,
    r0x4Chunk0_checked, r0x4Chunk1_checked, r0x4Chunk2_checked, r0x4Chunk3_checked,
    r0x4Chunk4_checked]
  unfold r0x4Group0Mask
  decide +kernel

end Sun273568.Prune17
