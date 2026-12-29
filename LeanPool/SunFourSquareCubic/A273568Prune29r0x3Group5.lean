/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group5 : List Cut :=
  r0x3Chunk25 ++ r0x3Chunk26 ++ r0x3Chunk27 ++ r0x3Chunk28 ++ r0x3Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group5Mask : Nat :=
  sunMask% [
    "18680b20c013424z26/20012z13/2z10/14001z135/8000004z102/2z10/18z42/6z18/800004z28",
    "/1z33/2z40/8z22/1025z23/94z32/a000000102z21/2z32/42z20/1400000003086z13/40080020",
    "00000090800080000080000614z30/81000002z22/21z38/1z25/1000008z64/40320c0000080000",
    "2z13/4z31/8z35/1z13/4100000100000090080ez10/600008z21/24z27/4140020004z10/108000",
    "04002ca80000061z46/4z4842/"]

theorem r0x3Group5_checked : removed layer0 (1,2,4) r0x3Group5 = r0x3Group5Mask := by
  simp only [r0x3Group5, removed_append,
    r0x3Chunk25_checked, r0x3Chunk26_checked, r0x3Chunk27_checked, r0x3Chunk28_checked,
    r0x3Chunk29_checked]
  unfold r0x3Group5Mask
  decide +kernel

end Sun273568.Prune29
