/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x4Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group0 : List Cut :=
  r0x4Chunk0 ++ r0x4Chunk1 ++ r0x4Chunk2 ++ r0x4Chunk3 ++ r0x4Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group0Mask : Nat :=
  sunMask% [
    "8z10/40000000003z18/6z24/c004z27/100020048081z16/8z16/3z43/4z52/80000000003z15/4",
    "0000002z39/4z22/80004118c00004220c2208022z10/1060000110008000401010000000001242z",
    "19/4200001z32/2000000002z10/84440000002000a8a0008000000000141800c8001208018z74/8",
    "z86/404z15/43000008z40/1z11/582z26/18000100000000010010240501z22/124000480290003",
    "04z41/4z43/8z22/22z32/"]

theorem r0x4Group0_checked : removed layer0 (2,1,4) r0x4Group0 = r0x4Group0Mask := by
  simp only [r0x4Group0, removed_append,
    r0x4Chunk0_checked, r0x4Chunk1_checked, r0x4Chunk2_checked, r0x4Chunk3_checked,
    r0x4Chunk4_checked]
  unfold r0x4Group0Mask
  decide +kernel

end Sun273568.Prune19
