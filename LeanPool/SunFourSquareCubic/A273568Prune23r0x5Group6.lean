/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x5Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group6 : List Cut :=
  r0x5Chunk30 ++ r0x5Chunk31 ++ r0x5Chunk32 ++ r0x5Chunk33 ++ r0x5Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group6Mask : Nat :=
  sunMask% [
    "a10508z92/800002z23/1z20/cz11/2z44/2z33/402z31/8z37/88z55/4z39/4z30/80000000022z",
    "51/8020000002z54/1101z49/48z22/1z79/10000004z32/6z35/400204z20/282z17/4z20/20400",
    "0004z19/2z30/41z14/2z21/20c00002z13/60000004z41/8cz21/20004z11/401400014z35/2z13",
    "/1102z18/40800040800000000020000000001000000004z18/2z30/202z18/1z46/80820208z18/",
    "80003002z15/400008z61/2z10/2z10/3100000000240080000004z25/2z51/430az10/400000004",
    "00000200000001000cz14/201z50/c14z3270/"]

theorem r0x5Group6_checked : removed layer0 (2,5,5) r0x5Group6 = r0x5Group6Mask := by
  simp only [r0x5Group6, removed_append,
    r0x5Chunk30_checked, r0x5Chunk31_checked, r0x5Chunk32_checked, r0x5Chunk33_checked,
    r0x5Chunk34_checked]
  unfold r0x5Group6Mask
  decide +kernel

end Sun273568.Prune23
