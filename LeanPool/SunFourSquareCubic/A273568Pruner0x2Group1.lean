/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x2Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group1 : List Cut :=
  r0x2Chunk5 ++ r0x2Chunk6 ++ r0x2Chunk7 ++ r0x2Chunk8 ++ r0x2Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group1Mask : Nat :=
  sunMask% [
    "24108z11/1000004900000802z11/5z37/28z35/5144000404220a48040800000100000020802z35",
    "/4040000002z28/4z35/cz22/81008z85/200000001821z11/24z11/2z24/10000003z27/108z11/",
    "100004z10/94008000104z19/1z72/10204z11/8z12/4z38/8z25/2402000008000000404002004c",
    "008cz22/182000088002z25/108z39/842z69/c000000008z58/806008000401z23/4z10/1000008",
    "z73/240008z14/4z99/20000240000000084z15/8z15/4c1z1366/"]

theorem r0x2Group1_checked : removed layer0 (1,0,3) r0x2Group1 = r0x2Group1Mask := by
  simp only [r0x2Group1, removed_append,
    r0x2Chunk5_checked, r0x2Chunk6_checked, r0x2Chunk7_checked, r0x2Chunk8_checked,
    r0x2Chunk9_checked]
  unfold r0x2Group1Mask
  decide +kernel

end Sun273568.Prune17
