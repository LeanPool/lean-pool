/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group3 : List Cut :=
  r0x4Chunk15 ++ r0x4Chunk16 ++ r0x4Chunk17 ++ r0x4Chunk18 ++ r0x4Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group3Mask : Nat :=
  sunMask% [
    "4002z11/421z25/250020000080008z13/3100440000000800031z11/310840080000202z18/8z11",
    "/20040000004010000401004z10/7f20849ec02101601001641012c821062000190424904208z11/",
    "9z19/4z10/10010000015z57/2az34/1440200100c610022z14/3100000000028z11/40200200000",
    "33z2769/"]

theorem r0x4Group3_checked : removed layer0 (2,1,4) r0x4Group3 = r0x4Group3Mask := by
  simp only [r0x4Group3, removed_append,
    r0x4Chunk15_checked, r0x4Chunk16_checked, r0x4Chunk17_checked, r0x4Chunk18_checked,
    r0x4Chunk19_checked]
  unfold r0x4Group3Mask
  decide +kernel

end Sun273568.Prune29
