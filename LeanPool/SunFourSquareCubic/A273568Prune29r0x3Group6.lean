/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group6 : List Cut :=
  r0x3Chunk30 ++ r0x3Chunk31 ++ r0x3Chunk32 ++ r0x3Chunk33 ++ r0x3Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group6Mask : Nat :=
  sunMask% [
    "4z30/2z16/8z50/1004z46/2z43/4040008z14/15022z37/5022000020440000088z14/1z20/48z3",
    "9/800a08z10/28z30/2z24/400014z11/a000002z35/44z18/2001z19/2020010000104000000204",
    "000009404z30/az10/8080000000006z17/800100c2062000400004z13/1a8z22/4000000001400a",
    "801000000200080cz34/180849z13/8080a800028022448z24/2z11/810000002008010000000002",
    "80002a0000000701011z6063/"]

theorem r0x3Group6_checked : removed layer0 (1,2,4) r0x3Group6 = r0x3Group6Mask := by
  simp only [r0x3Group6, removed_append,
    r0x3Chunk30_checked, r0x3Chunk31_checked, r0x3Chunk32_checked, r0x3Chunk33_checked,
    r0x3Chunk34_checked]
  unfold r0x3Group6Mask
  decide +kernel

end Sun273568.Prune29
