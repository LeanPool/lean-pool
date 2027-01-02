/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group0 : List Cut :=
  r0x3Chunk0 ++ r0x3Chunk1 ++ r0x3Chunk2 ++ r0x3Chunk3 ++ r0x3Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group0Mask : Nat :=
  sunMask% [
    "18c00008z20/6118z22/108c023z13/40000008z74/2z39/8044z35/208z22/1221z16/100442000",
    "00100008000001000088z11/104800044z67/40002z10/210511z16/81088z25/711z13/88000400",
    "001888202011z10/4z62/4z92/1z67/1z38/c4224z16/100000600200440000000008000002z12/2",
    "z81/8400000108002z25/4000224z17/112z10/8z60/90000004z11/10400cz48/8018z22/cz18/2",
    "z17/az57/cz33/"]

theorem r0x3Group0_checked : removed layer0 (1,2,4) r0x3Group0 = r0x3Group0Mask := by
  simp only [r0x3Group0, removed_append,
    r0x3Chunk0_checked, r0x3Chunk1_checked, r0x3Chunk2_checked, r0x3Chunk3_checked,
    r0x3Chunk4_checked]
  unfold r0x3Group0Mask
  decide +kernel

end Sun273568.Prune29
