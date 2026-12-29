/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x3Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group1 : List Cut :=
  r0x3Chunk5 ++ r0x3Chunk6 ++ r0x3Chunk7 ++ r0x3Chunk8 ++ r0x3Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group1Mask : Nat :=
  sunMask% [
    "800240002000000210000000820005040800000100208000002000008z10/8000008z25/2z24/4z3",
    "3/801z23/2z17/8000800002z47/2z30/1z24/18z23/2z18/48z42/1z23/14z36/20000008z39/88",
    "z51/44z27/208z41/1090010480080000000004200010002002z10/8z30/40200000400000003000",
    "08z36/8z34/1802z10/2008z34/44z30/41z24/8c0000000004z16/202400000002096084z10/101",
    "4008z17/40000000108z11/8z22/1z31/103z11/5z16/1808z51/10c0000c0100001908810000000",
    "0bz618/"]

theorem r0x3Group1_checked : removed layer0 (1,2,4) r0x3Group1 = r0x3Group1Mask := by
  simp only [r0x3Group1, removed_append,
    r0x3Chunk5_checked, r0x3Chunk6_checked, r0x3Chunk7_checked, r0x3Chunk8_checked,
    r0x3Chunk9_checked]
  unfold r0x3Group1Mask
  decide +kernel

end Sun273568.Prune23
