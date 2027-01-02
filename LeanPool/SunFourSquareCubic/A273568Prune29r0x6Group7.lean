/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group7 : List Cut :=
  r0x6Chunk35 ++ r0x6Chunk36 ++ r0x6Chunk37 ++ r0x6Chunk38 ++ r0x6Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group7Mask : Nat :=
  sunMask% [
    "c004z33/10002400000000020860080108000042z26/4962z12/91z10/b0000000006200010008z2",
    "1/14z110/804004z15/8008z41/1z63/42z49/8z87/4002z11/2z34/100200800001000008010000",
    "0000a000001084z29/2000000005000000080a40000200001004000400410803d3z10/128z27/400",
    "00001a0020000140114411000000200100008000848400040102801000a041818ez10/1100003z69",
    "29/"]

theorem r0x6Group7_checked : removed layer0 (3,0,1) r0x6Group7 = r0x6Group7Mask := by
  simp only [r0x6Group7, removed_append,
    r0x6Chunk35_checked, r0x6Chunk36_checked, r0x6Chunk37_checked, r0x6Chunk38_checked,
    r0x6Chunk39_checked]
  unfold r0x6Group7Mask
  decide +kernel

end Sun273568.Prune29
