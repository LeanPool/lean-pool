/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x1Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group0 : List Cut :=
  r0x1Chunk0 ++ r0x1Chunk1 ++ r0x1Chunk2 ++ r0x1Chunk3 ++ r0x1Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group0Mask : Nat :=
  sunMask% [
    "40004000000101z17/1z18/28z50/1000000081012z14/2z20/408008z23/2001az18/6004z10/20",
    "001z47/280000000400400002z60/40100008408z13/3010000005z36/11z16/8000001z10/c2bz1",
    "3/320000002c11000000c80000100c0160002401000010008020001z25/880300000004000018z10",
    "/2020101000000002022az30/111z21/150080142z12/4z14/10800000004z15/2z16/100az33/10",
    "0a00000001000000000100008z12/8108z14/21z109/2z69/"]

theorem r0x1Group0_checked : removed layer0 (0,4,4) r0x1Group0 = r0x1Group0Mask := by
  simp only [r0x1Group0, removed_append,
    r0x1Chunk0_checked, r0x1Chunk1_checked, r0x1Chunk2_checked, r0x1Chunk3_checked,
    r0x1Chunk4_checked]
  unfold r0x1Group0Mask
  decide +kernel

end Sun273568.Prune23
