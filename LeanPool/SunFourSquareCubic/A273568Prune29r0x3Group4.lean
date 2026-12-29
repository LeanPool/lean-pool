/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group4 : List Cut :=
  r0x3Chunk20 ++ r0x3Chunk21 ++ r0x3Chunk22 ++ r0x3Chunk23 ++ r0x3Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group4Mask : Nat :=
  sunMask% [
    "100001800cz12/3084100cz14/40000000004z34/40048204z12/20010008z10/8z41/144z69/110",
    "0000008z39/400000100002z10/83z126/1001z70/4020884000000018442z11/2001z14/2z10/88",
    "4128000004000000401000008000010402z12/4z55/10cz18/108000001z17/14000000241120000",
    "0000041z42/201z17/8z22/2042110041004z24/5000810008021100001z11/4011z13/2z115/481",
    "01001009z27/934e88z3766/"]

theorem r0x3Group4_checked : removed layer0 (1,2,4) r0x3Group4 = r0x3Group4Mask := by
  simp only [r0x3Group4, removed_append,
    r0x3Chunk20_checked, r0x3Chunk21_checked, r0x3Chunk22_checked, r0x3Chunk23_checked,
    r0x3Chunk24_checked]
  unfold r0x3Group4Mask
  decide +kernel

end Sun273568.Prune29
