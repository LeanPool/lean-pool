/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x2Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group7 : List Cut :=
  r0x2Chunk35 ++ r0x2Chunk36 ++ r0x2Chunk37 ++ r0x2Chunk38 ++ r0x2Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group7Mask : Nat :=
  sunMask% [
    "8z17/502000080000008c0008000000000100000240000010200000042z15/10201z25/82z14/200",
    "00000918z15/c23z10/4z128/11001z16/49020424000000200000004081z12/2z14/80000020014",
    "1008z18/2z40/8z20/802z192/4005z27/1z15/2z135/8z10/8z13/1z40/2z71/c0000440000c01z",
    "48/404z11/88840cz17/8002000000088060000015d0c0000000028011403000100508010d220100",
    "03000018z195/2z12/8z18/4z8254/"]

theorem r0x2Group7_checked : removed layer0 (1,0,3) r0x2Group7 = r0x2Group7Mask := by
  simp only [r0x2Group7, removed_append,
    r0x2Chunk35_checked, r0x2Chunk36_checked, r0x2Chunk37_checked, r0x2Chunk38_checked,
    r0x2Chunk39_checked]
  unfold r0x2Group7Mask
  decide +kernel

end Sun273568.Prune29
