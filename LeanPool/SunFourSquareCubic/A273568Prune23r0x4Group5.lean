/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x4Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group5 : List Cut :=
  r0x4Chunk25 ++ r0x4Chunk26 ++ r0x4Chunk27 ++ r0x4Chunk28 ++ r0x4Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group5Mask : Nat :=
  sunMask% [
    "85z21/110000040000000001400000000010000001z36/4100000008z25/122000088000002z15/5",
    "008000022008005001864002z25/244z24/22000000000520000000048z25/4001z10/1z25/2z28/",
    "408z30/8z91/4000a1000000001z16/400028z18/40001000060100400005z40/2z23/402z13/8z1",
    "3/15000000005z22/e06085050210081080c1z19/40400004188z24/121100000000040000000040",
    "00000008000001000000b00a200011z17/3z34/1z49/28z4115/"]

theorem r0x4Group5_checked : removed layer0 (2,1,4) r0x4Group5 = r0x4Group5Mask := by
  simp only [r0x4Group5, removed_append,
    r0x4Chunk25_checked, r0x4Chunk26_checked, r0x4Chunk27_checked, r0x4Chunk28_checked,
    r0x4Chunk29_checked]
  unfold r0x4Group5Mask
  decide +kernel

end Sun273568.Prune23
