/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x2Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group5 : List Cut :=
  r0x2Chunk25 ++ r0x2Chunk26 ++ r0x2Chunk27 ++ r0x2Chunk28 ++ r0x2Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group5Mask : Nat :=
  sunMask% [
    "224680400000000022z24/20204z19/20200008000000802z15/8000000004z20/2001z19/4z63/3",
    "00000011a00000001000000008a00000000a80000000020084002108000008128400000000080a00",
    "042094z15/2000000104z15/10818801800001400cz11/800000180800004z11/4z21/210130404z",
    "18/8z19/4z19/4308002z12/4z22/c0000020000000800100000000c084z26/80004000482000000",
    "1z46/4z16/8z15/1z35/4z30/80100080000008814000004cz20/48z4296/"]

theorem r0x2Group5_checked : removed layer0 (1,0,3) r0x2Group5 = r0x2Group5Mask := by
  simp only [r0x2Group5, removed_append,
    r0x2Chunk25_checked, r0x2Chunk26_checked, r0x2Chunk27_checked, r0x2Chunk28_checked,
    r0x2Chunk29_checked]
  unfold r0x2Group5Mask
  decide +kernel

end Sun273568.Prune23
