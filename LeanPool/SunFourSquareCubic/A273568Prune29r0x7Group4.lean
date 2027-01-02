/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group4 : List Cut :=
  r0x7Chunk20 ++ r0x7Chunk21 ++ r0x7Chunk22 ++ r0x7Chunk23 ++ r0x7Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group4Mask : Nat :=
  sunMask% [
    "603z16/2188080400046z17/182z16/18z17/1400208z14/3023040000000811820003z34/2z11/2",
    "0001z33/8z117/1008z16/4z11/82z71/1z52/4z31/1402408z14/281706000000040b0200000000",
    "0418z28/606000060c20c008z10/4z17/505010a00404280000000a0304z21/80000404280000019",
    "z22/94000002z15/80c0000020000008802z32/100002z17/800008z52/2z3659/"]

theorem r0x7Group4_checked : removed layer0 (3,3,5) r0x7Group4 = r0x7Group4Mask := by
  simp only [r0x7Group4, removed_append,
    r0x7Chunk20_checked, r0x7Chunk21_checked, r0x7Chunk22_checked, r0x7Chunk23_checked,
    r0x7Chunk24_checked]
  unfold r0x7Group4Mask
  decide +kernel

end Sun273568.Prune29
