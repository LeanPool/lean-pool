/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group5 : List Cut :=
  r0x0Chunk25 ++ r0x0Chunk26 ++ r0x0Chunk27 ++ r0x0Chunk28 ++ r0x0Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group5Mask : Nat :=
  sunMask% [
    "2z19/1z17/3z13/202z38/800000001z109/12408a18z14/40c00410408z12/cz10/818a08000000",
    "0040000000002400010a0800000000822004000040000001000000000100000010008z17/2010000",
    "1001z10/900088z13/20010000000024c480002008z44/8z24/8z10/8z23/80000880c004z14/904",
    "216000001000000046016000008000000040400000201z15/5800409000000010000200c20000800",
    "80002z15/4002402z11/10200102z32/110080000000048z5229/"]

theorem r0x0Group5_checked : removed layer0 (0,1,3) r0x0Group5 = r0x0Group5Mask := by
  simp only [r0x0Group5, removed_append,
    r0x0Chunk25_checked, r0x0Chunk26_checked, r0x0Chunk27_checked, r0x0Chunk28_checked,
    r0x0Chunk29_checked]
  unfold r0x0Group5Mask
  decide +kernel

end Sun273568.Prune29
