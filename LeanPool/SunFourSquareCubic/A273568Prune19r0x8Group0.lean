/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x8Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group0 : List Cut :=
  r0x8Chunk0 ++ r0x8Chunk1 ++ r0x8Chunk2 ++ r0x8Chunk3 ++ r0x8Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group0Mask : Nat :=
  sunMask% [
    "10200000010200004z26/c010e88100004000c000900000050154010000008z14/4008z19/c03410",
    "2c400280000000009z11/c6a00212808z40/4z15/1508z26/2b00128040d3z11/2801z47/20004z3",
    "2/1014800000000014800001z14/4803000d001100002000000000804z63/4000000000120080000",
    "0000180008264000200044z11/18008z10/4100000000018804z22/"]

theorem r0x8Group0_checked : removed layer0 (4,0,4) r0x8Group0 = r0x8Group0Mask := by
  simp only [r0x8Group0, removed_append,
    r0x8Chunk0_checked, r0x8Chunk1_checked, r0x8Chunk2_checked, r0x8Chunk3_checked,
    r0x8Chunk4_checked]
  unfold r0x8Group0Mask
  decide +kernel

end Sun273568.Prune19
