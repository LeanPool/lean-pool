/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x8Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group0 : List Cut :=
  r0x8Chunk0 ++ r0x8Chunk1 ++ r0x8Chunk2 ++ r0x8Chunk3 ++ r0x8Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group0Mask : Nat :=
  sunMask% [
    "14014508048402z11/1z50/8000000048z17/1100000180000050000800000004210000022010000",
    "48z13/102600210440000080180100004z10/81008000000185400080406z15/210000010a000830",
    "014z18/1z37/14z11/4z10/304050000030010000280034z45/28146800008000c00800040200000",
    "030000000102000014000800002z65/8z44/1z40/200350000000862z21/20021000000008008800",
    "00"]

theorem r0x8Group0_checked : removed layer0 (4,0,4) r0x8Group0 = r0x8Group0Mask := by
  simp only [r0x8Group0, removed_append,
    r0x8Chunk0_checked, r0x8Chunk1_checked, r0x8Chunk2_checked, r0x8Chunk3_checked,
    r0x8Chunk4_checked]
  unfold r0x8Group0Mask
  decide +kernel

end Sun273568.Prune23
