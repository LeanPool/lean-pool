/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x0Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group2 : List Cut :=
  r0x0Chunk10 ++ r0x0Chunk11 ++ r0x0Chunk12 ++ r0x0Chunk13 ++ r0x0Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group2Mask : Nat :=
  sunMask% [
    "80400000084011z77/4z59/2z37/1440000000408000804004z14/4000001000004000002z14/880",
    "4z26/2040000014021z43/4z86/51z12/4002z13/11z11/800004000000004z13/230080c0024000",
    "0000002108180980340c060600208z35/1z14/1000001z18/3100001z16/6c000000040080000000",
    "4000200c0280001z18/804z24/4241z16/819z17/1z11/10000000002982428z16/2000180000001",
    "04z15/411z24/4z10/2z11/442z2221/"]

theorem r0x0Group2_checked : removed layer0 (0,1,3) r0x0Group2 = r0x0Group2Mask := by
  simp only [r0x0Group2, removed_append,
    r0x0Chunk10_checked, r0x0Chunk11_checked, r0x0Chunk12_checked, r0x0Chunk13_checked,
    r0x0Chunk14_checked]
  unfold r0x0Group2Mask
  decide +kernel

end Sun273568.Prune19
