/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x9Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group2 : List Cut :=
  r0x9Chunk10 ++ r0x9Chunk11 ++ r0x9Chunk12 ++ r0x9Chunk13 ++ r0x9Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group2Mask : Nat :=
  sunMask% [
    "e0004145a030014a91000010000440084z15/2008z16/21820021z10/6000001000cz11/18001z68",
    "/4z21/1z60/4z21/80fz11/3b4z11/8z77/10080000006z42/4000002000041z18/8000200200000",
    "09z27/50000080401z37/104z33/4e10000000044038400128010000200000000020a0000008d800",
    "a00000040000000300008z22/1z30/2d000000000400002z11/1z35/4e1cz1407/"]

theorem r0x9Group2_checked : removed layer0 (4,1,2) r0x9Group2 = r0x9Group2Mask := by
  simp only [r0x9Group2, removed_append,
    r0x9Chunk10_checked, r0x9Chunk11_checked, r0x9Chunk12_checked, r0x9Chunk13_checked,
    r0x9Chunk14_checked]
  unfold r0x9Group2Mask
  decide +kernel

end Sun273568.Prune19
