/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x0Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x0Group3 : List Cut :=
  r0x0Chunk15 ++ r0x0Chunk16 ++ r0x0Chunk17 ++ r0x0Chunk18 ++ r0x0Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x0Group3Mask : Nat :=
  sunMask% [
    "90000480224c04a4z12/1z18/1020000004z130/80002z29/2z129/40100000002z37/a048z32/2z",
    "24/8120000002z19/2z206/4400002z30/51200000001z61/810000480000002z13/280104z20/2z",
    "25/10020000008049z30/8000008002044100040020008z18/1c0352700511002000802000000001",
    "400010008z19/400000100000400009000005000040010000048z43/314200404000001050040001",
    "28400004800002z22/40002z23/8z3212/"]

theorem r0x0Group3_checked : removed layer0 (0,1,3) r0x0Group3 = r0x0Group3Mask := by
  simp only [r0x0Group3, removed_append,
    r0x0Chunk15_checked, r0x0Chunk16_checked, r0x0Chunk17_checked, r0x0Chunk18_checked,
    r0x0Chunk19_checked]
  unfold r0x0Group3Mask
  decide +kernel

end Sun273568.Prune29
