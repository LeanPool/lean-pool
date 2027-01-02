/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group8 : List Cut :=
  r0x5Chunk40 ++ r0x5Chunk41 ++ r0x5Chunk42 ++ r0x5Chunk43 ++ r0x5Chunk44

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group8Mask : Nat :=
  sunMask% [
    "6z17/20002802000az91/882800100040000000002020000000004152z18/508z21/84000008z22/",
    "402z11/440084008z10/8800010001z11/38z15/20008z19/4z26/10001z17/1z83/304z22/81z22",
    "/8z31/80800000000802z11/300420000000108z11/10000610000000080000000200000400002z2",
    "2/4z10/4828z16/200008020a04400000040400005002z24/20040000002z48/16000009z24/4z44",
    "/2004z17/20002z12/4z76/1048404804808484a0002444z5523/"]

theorem r0x5Group8_checked : removed layer0 (2,5,5) r0x5Group8 = r0x5Group8Mask := by
  simp only [r0x5Group8, removed_append,
    r0x5Chunk40_checked, r0x5Chunk41_checked, r0x5Chunk42_checked, r0x5Chunk43_checked,
    r0x5Chunk44_checked]
  unfold r0x5Group8Mask
  decide +kernel

end Sun273568.Prune29
