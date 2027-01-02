/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x10Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group5 : List Cut :=
  r0x10Chunk25 ++ r0x10Chunk26 ++ r0x10Chunk27 ++ r0x10Chunk28 ++ r0x10Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group5Mask : Nat :=
  sunMask% [
    "284400000c00000100000000218z22/2z22/1z28/430002001192100400a90000000080000000002",
    "0000000d8000a00230008100c005000408000000001z18/c104002z15/1z17/4z31/3z18/1z12/40",
    "8z18/2z11/az20/20000000432040000000209z20/90202z10/18000000400001000000008400400",
    "00081800000004044001000088z11/50000084040000801z31/2z11/4z17/900000004z282/8z16/",
    "4z24/8z16/4z23/2282z11/4z15/2z39/1z21/2002z51/10000884z3623/"]

theorem r0x10Group5_checked : removed layer0 (5,2,5) r0x10Group5 = r0x10Group5Mask := by
  simp only [r0x10Group5, removed_append,
    r0x10Chunk25_checked, r0x10Chunk26_checked, r0x10Chunk27_checked, r0x10Chunk28_checked,
    r0x10Chunk29_checked]
  unfold r0x10Group5Mask
  decide +kernel

end Sun273568.Prune23
