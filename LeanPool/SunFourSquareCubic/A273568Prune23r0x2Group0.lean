/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x2Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group0 : List Cut :=
  r0x2Chunk0 ++ r0x2Chunk1 ++ r0x2Chunk2 ++ r0x2Chunk3 ++ r0x2Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group0Mask : Nat :=
  sunMask% [
    "4004052008z12/2z14/2200420500000008z11/20020c00000001000000000442z14/c0084z11/a1",
    "00000800000000144z36/22000005000000001004000000000800dz10/8z19/31z20/1z12/2z55/1",
    "z91/4z23/202z17/410008z45/2z39/120000208z33/104000004z81/8008z26/1z36/4z120/4z10",
    "/4z29/8z28/40002z12/23809000004000000000180200000000180220084z10/20000000024z11/",
    "80001z58/40028z18/6420221z12/4800840000001z19/108z15/a004z16/2z15/4004z92/201000",
    "04z40/"]

theorem r0x2Group0_checked : removed layer0 (1,0,3) r0x2Group0 = r0x2Group0Mask := by
  simp only [r0x2Group0, removed_append,
    r0x2Chunk0_checked, r0x2Chunk1_checked, r0x2Chunk2_checked, r0x2Chunk3_checked,
    r0x2Chunk4_checked]
  unfold r0x2Group0Mask
  decide +kernel

end Sun273568.Prune23
