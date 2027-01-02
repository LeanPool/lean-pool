/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group6 : List Cut :=
  r0x5Chunk30 ++ r0x5Chunk31 ++ r0x5Chunk32 ++ r0x5Chunk33 ++ r0x5Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group6Mask : Nat :=
  sunMask% [
    "10004000c00c002000000000301z12/820000001000000000304z13/2z13/404000a5002808404a0",
    "00000008005000022000880000140000000108z18/89z10/200010001z13/8020214800501000140",
    "0000001000az11/40002z45/2z22/212101z35/800000010010004z18/88z21/4040000000004604",
    "02858000a0002010400050000000040080001400000018z25/4040480000000008400008044z16/1",
    "00000002810080042002z11/10800100000004z4174/"]

theorem r0x5Group6_checked : removed layer0 (2,5,5) r0x5Group6 = r0x5Group6Mask := by
  simp only [r0x5Group6, removed_append,
    r0x5Chunk30_checked, r0x5Chunk31_checked, r0x5Chunk32_checked, r0x5Chunk33_checked,
    r0x5Chunk34_checked]
  unfold r0x5Group6Mask
  decide +kernel

end Sun273568.Prune29
