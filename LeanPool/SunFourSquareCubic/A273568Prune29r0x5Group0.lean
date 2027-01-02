/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group0 : List Cut :=
  r0x5Chunk0 ++ r0x5Chunk1 ++ r0x5Chunk2 ++ r0x5Chunk3 ++ r0x5Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group0Mask : Nat :=
  sunMask% [
    "805z12/2c100000014z16/400208008z20/8080140020050000808z13/80008z17/42z17/2z143/2",
    "33000208804z11/8000000011000208001z12/4000004z48/404008003002z15/400000080400000",
    "80000000800028z24/5z28/80006000001z29/a6z45/13006z15/4300009000002z20/9000008000",
    "0000004z43/200180100d800000020a011002c0464004034z22/1z11/44002000010000001az12/2",
    "0000005980"]

theorem r0x5Group0_checked : removed layer0 (2,5,5) r0x5Group0 = r0x5Group0Mask := by
  simp only [r0x5Group0, removed_append,
    r0x5Chunk0_checked, r0x5Chunk1_checked, r0x5Chunk2_checked, r0x5Chunk3_checked,
    r0x5Chunk4_checked]
  unfold r0x5Group0Mask
  decide +kernel

end Sun273568.Prune29
