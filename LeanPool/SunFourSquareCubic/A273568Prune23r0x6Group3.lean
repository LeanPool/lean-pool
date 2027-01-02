/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x6Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group3 : List Cut :=
  r0x6Chunk15 ++ r0x6Chunk16 ++ r0x6Chunk17 ++ r0x6Chunk18 ++ r0x6Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group3Mask : Nat :=
  sunMask% [
    "8z38/4004z17/4z14/300c01z48/2068z20/8z22/4z73/40az16/200000002z13/80000028z11/40",
    "100000c00000080000004z23/100000000010001z105/28z20/8z103/1000000002000000001z149",
    "/601c00000000034z67/8z102/1z125/14z31/8z23/801z27/100040000000008z17/605z16/4004",
    "00000010210080008z10/40000048000200000002z28/100104098000004z14/4000000000141000",
    "0081z41/88z13/8z28/2002200000111z12/20000000010000004z78/801z41/8z42/80000021042",
    "0004001z14/1z62/188000101z29/2e00038z2111/"]

theorem r0x6Group3_checked : removed layer0 (3,0,1) r0x6Group3 = r0x6Group3Mask := by
  simp only [r0x6Group3, removed_append,
    r0x6Chunk15_checked, r0x6Chunk16_checked, r0x6Chunk17_checked, r0x6Chunk18_checked,
    r0x6Chunk19_checked]
  unfold r0x6Group3Mask
  decide +kernel

end Sun273568.Prune23
