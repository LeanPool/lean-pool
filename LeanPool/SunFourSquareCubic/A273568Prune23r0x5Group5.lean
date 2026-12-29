/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x5Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group5 : List Cut :=
  r0x5Chunk25 ++ r0x5Chunk26 ++ r0x5Chunk27 ++ r0x5Chunk28 ++ r0x5Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group5Mask : Nat :=
  sunMask% [
    "a08204z13/60001002z60/4z48/40000004z37/200000000040010448000000000204z10/1000001",
    "01z20/2000000001z45/4004000106040020c1081821z20/4000008z11/120000000005400040010",
    "a0c1891830000008z14/43881z11/810000010004000000608002080081015z23/8z15/2z19/2001",
    "080423000010000001z14/12180046000018001z25/1z38/1z27/1210000100020006z19/4300001",
    "8005z16/1z2536/"]

theorem r0x5Group5_checked : removed layer0 (2,5,5) r0x5Group5 = r0x5Group5Mask := by
  simp only [r0x5Group5, removed_append,
    r0x5Chunk25_checked, r0x5Chunk26_checked, r0x5Chunk27_checked, r0x5Chunk28_checked,
    r0x5Chunk29_checked]
  unfold r0x5Group5Mask
  decide +kernel

end Sun273568.Prune23
