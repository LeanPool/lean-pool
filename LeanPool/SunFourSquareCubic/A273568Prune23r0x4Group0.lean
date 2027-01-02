/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x4Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group0 : List Cut :=
  r0x4Chunk0 ++ r0x4Chunk1 ++ r0x4Chunk2 ++ r0x4Chunk3 ++ r0x4Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group0Mask : Nat :=
  sunMask% [
    "900400002400000000081z18/11421000000001z39/8z15/1z24/144020008000024000000800800",
    "0000001z16/41z26/200014z32/20000000201z20/8000044z16/az20/4z27/8z33/2z10/44z15/4",
    "00001800000008z14/8z14/1z24/41z14/1z21/200002z13/114z43/940200000000800000000040",
    "14000000000100091802400000001023400001008000000028z22/402z28/2z25/1z15/48z109/80",
    "0080000200000000801z27/1z20/80400001z19/8z21/400000002z15/24z52/1000000008080088",
    "100000002100000008z13/18z22/cz78/44z28/2z57/14z46/2"]

theorem r0x4Group0_checked : removed layer0 (2,1,4) r0x4Group0 = r0x4Group0Mask := by
  simp only [r0x4Group0, removed_append,
    r0x4Chunk0_checked, r0x4Chunk1_checked, r0x4Chunk2_checked, r0x4Chunk3_checked,
    r0x4Chunk4_checked]
  unfold r0x4Group0Mask
  decide +kernel

end Sun273568.Prune23
