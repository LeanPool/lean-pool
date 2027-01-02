/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x5Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group0 : List Cut :=
  r0x5Chunk0 ++ r0x5Chunk1 ++ r0x5Chunk2 ++ r0x5Chunk3 ++ r0x5Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group0Mask : Nat :=
  sunMask% [
    "320c00000a06110c4c04a18c04010030600000008z16/20800000008000a00000009800000020004",
    "c26000010004z10/26010000000001c00000001812108z19/108400000002z17/813000000000800",
    "0001800826z13/401z25/10042100000200000800400048z22/4z32/2z14/8000020100ez10/7z25",
    "/4020040000100000008000000001z30/8z21/9004z11/401000100108000000010008z12/800800",
    "100000000010004z10/200"]

theorem r0x5Group0_checked : removed layer0 (2,5,5) r0x5Group0 = r0x5Group0Mask := by
  simp only [r0x5Group0, removed_append,
    r0x5Chunk0_checked, r0x5Chunk1_checked, r0x5Chunk2_checked, r0x5Chunk3_checked,
    r0x5Chunk4_checked]
  unfold r0x5Group0Mask
  decide +kernel

end Sun273568.Prune19
