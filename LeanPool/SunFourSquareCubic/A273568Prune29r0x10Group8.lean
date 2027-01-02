/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group8 : List Cut :=
  r0x10Chunk40 ++ r0x10Chunk41 ++ r0x10Chunk42 ++ r0x10Chunk43 ++ r0x10Chunk44

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group8Mask : Nat :=
  sunMask% [
    "c8000008z30/81z68/11000001000000800402000042z12/12080az15/400401z15/4z13/1z14/20",
    "8000208z69/4z43/20000800020188z18/200000001004z15/8z32/11004z95/4z11/15000005002",
    "z44/84000204z12/21041000002082z15/208z98/1100000000500002z51/2344z27/a2z12/28808",
    "800004z35/8096z41/9z26/16000004004z329/400840008284dz15/8a92000000000422z17/1418",
    "00000093z8301/"]

theorem r0x10Group8_checked : removed layer0 (5,2,5) r0x10Group8 = r0x10Group8Mask := by
  simp only [r0x10Group8, removed_append,
    r0x10Chunk40_checked, r0x10Chunk41_checked, r0x10Chunk42_checked, r0x10Chunk43_checked,
    r0x10Chunk44_checked]
  unfold r0x10Group8Mask
  decide +kernel

end Sun273568.Prune29
