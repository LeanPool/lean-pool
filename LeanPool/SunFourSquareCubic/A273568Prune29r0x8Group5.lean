/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group5 : List Cut :=
  r0x8Chunk25 ++ r0x8Chunk26 ++ r0x8Chunk27 ++ r0x8Chunk28 ++ r0x8Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group5Mask : Nat :=
  sunMask% [
    "8004z17/2001z10/104c0000200002z59/8642z18/19z20/480021z33/c000c8z40/400008000006",
    "0400021102z14/40000001200000084000000004080018000002z10/4z68/40000001z18/2082001",
    "0208z39/422811143114030808z12/80000002z14/80008z37/9z13/180840000004z40/82001z23",
    "/8z14/2003z22/28008002z36/1z56/8z35/8z25/8001z47/206030816z16/2081z144/2z91/2z64",
    "/8z37/2z19/1000000c021z5073/"]

theorem r0x8Group5_checked : removed layer0 (4,0,4) r0x8Group5 = r0x8Group5Mask := by
  simp only [r0x8Group5, removed_append,
    r0x8Chunk25_checked, r0x8Chunk26_checked, r0x8Chunk27_checked, r0x8Chunk28_checked,
    r0x8Chunk29_checked]
  unfold r0x8Group5Mask
  decide +kernel

end Sun273568.Prune29
