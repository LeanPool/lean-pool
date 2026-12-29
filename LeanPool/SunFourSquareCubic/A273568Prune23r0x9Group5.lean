/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x9Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group5 : List Cut :=
  r0x9Chunk25 ++ r0x9Chunk26 ++ r0x9Chunk27 ++ r0x9Chunk28 ++ r0x9Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group5Mask : Nat :=
  sunMask% [
    "4z23/28001000000008z14/8z52/1000800004z72/108000000024z25/36000bz26/1z27/1000000",
    "00260003z30/4004z56/140000804z10/500000001z14/200018042z13/29000000001z36/240002",
    "z15/8000000000408z15/101z13/4z34/1z17/1z11/4z21/808022030028000001004z24/a109000",
    "000442210000004z11/1z27/80044z13/4412000000040002600008z27/200008400004000000004",
    "422d000142408z74/8z11/30200000000208c20a000005z4030/"]

theorem r0x9Group5_checked : removed layer0 (4,1,2) r0x9Group5 = r0x9Group5Mask := by
  simp only [r0x9Group5, removed_append,
    r0x9Chunk25_checked, r0x9Chunk26_checked, r0x9Chunk27_checked, r0x9Chunk28_checked,
    r0x9Chunk29_checked]
  unfold r0x9Group5Mask
  decide +kernel

end Sun273568.Prune23
