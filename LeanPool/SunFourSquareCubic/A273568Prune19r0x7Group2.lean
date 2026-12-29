/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x7Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group2 : List Cut :=
  r0x7Chunk10 ++ r0x7Chunk11 ++ r0x7Chunk12 ++ r0x7Chunk13 ++ r0x7Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group2Mask : Nat :=
  sunMask% [
    "2z20/800440001z43/4b020118000000000c08000040000000008z26/4008e080000000828041z14",
    "/2z16/2801000000002z17/2z26/4z21/8cz14/3001c0000200e01040000000008000000008z61/8",
    "z14/1z73/1z15/801140000001z70/110c08640000000011000000248z35/8z69/8z115/8z21/8z1",
    "1/480000010000000008z87/1z50/4010044z55/4z54/10040000008000008000008210110000080",
    "080080000000101z15/2002z10/424080000000611z26/2z43/10cz10/2z22/cz14/400000004z16",
    "23/"]

theorem r0x7Group2_checked : removed layer0 (3,3,5) r0x7Group2 = r0x7Group2Mask := by
  simp only [r0x7Group2, removed_append,
    r0x7Chunk10_checked, r0x7Chunk11_checked, r0x7Chunk12_checked, r0x7Chunk13_checked,
    r0x7Chunk14_checked]
  unfold r0x7Group2Mask
  decide +kernel

end Sun273568.Prune19
