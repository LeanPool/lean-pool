/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group5 : List Cut :=
  r0x4Chunk25 ++ r0x4Chunk26 ++ r0x4Chunk27 ++ r0x4Chunk28 ++ r0x4Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group5Mask : Nat :=
  sunMask% [
    "342300023z21/800a0000030000100cz57/1004z60/4z13/8008z29/8z109/2z105/100800804z31",
    "/84z24/2z35/4004422000010000022880000015az14/400000140000001002084008z22/2000000",
    "000208z26/21z11/184z18/c006984000528028z21/4z30/8z27/500000000880000400000800000",
    "0100401z34/8004z13/452000000062080080044000000004431df40008224040208z4353/"]

theorem r0x4Group5_checked : removed layer0 (2,1,4) r0x4Group5 = r0x4Group5Mask := by
  simp only [r0x4Group5, removed_append,
    r0x4Chunk25_checked, r0x4Chunk26_checked, r0x4Chunk27_checked, r0x4Chunk28_checked,
    r0x4Chunk29_checked]
  unfold r0x4Group5Mask
  decide +kernel

end Sun273568.Prune29
