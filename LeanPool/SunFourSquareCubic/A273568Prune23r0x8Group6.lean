/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x8Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group6 : List Cut :=
  r0x8Chunk30 ++ r0x8Chunk31 ++ r0x8Chunk32 ++ r0x8Chunk33 ++ r0x8Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group6Mask : Nat :=
  sunMask% [
    "1z10/14c28000080310432000004z17/14z16/6400014000c8z31/10000080322d80021200089030",
    "400000220080282z21/42z16/4000324004800006400000000cz29/800800000002084000284118a",
    "00004000000010az33/40000001000008z14/1z13/480000008002z11/10400002z22/1z11/84z10",
    "/84z10/31002z107/400004z20/800000008004z17/8172z16/1c80000000068z4854/"]

theorem r0x8Group6_checked : removed layer0 (4,0,4) r0x8Group6 = r0x8Group6Mask := by
  simp only [r0x8Group6, removed_append,
    r0x8Chunk30_checked, r0x8Chunk31_checked, r0x8Chunk32_checked, r0x8Chunk33_checked,
    r0x8Chunk34_checked]
  unfold r0x8Group6Mask
  decide +kernel

end Sun273568.Prune23
