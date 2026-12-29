/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x2Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x2Group4 : List Cut :=
  r0x2Chunk20 ++ r0x2Chunk21 ++ r0x2Chunk22 ++ r0x2Chunk23 ++ r0x2Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x2Group4Mask : Nat :=
  sunMask% [
    "1z28/22z41/1z28/2z20/100000200002z55/8z28/4001z12/9092z10/c2db0000801054d8000001",
    "z11/40248z10/8z22/10001z10/4z17/400300408z10/19010021000800042400000000012z14/4z",
    "11/84z13/9002005004841002d90000000056c800000100000480020406480000000100108z10/12",
    "z33/4z20/5z45/1z10/1z11/5z47/4000000001z59/5000008z11/1001z11/4008z15/20000002cz",
    "18/8z3450/"]

theorem r0x2Group4_checked : removed layer0 (1,0,3) r0x2Group4 = r0x2Group4Mask := by
  simp only [r0x2Group4, removed_append,
    r0x2Chunk20_checked, r0x2Chunk21_checked, r0x2Chunk22_checked, r0x2Chunk23_checked,
    r0x2Chunk24_checked]
  unfold r0x2Group4Mask
  decide +kernel

end Sun273568.Prune23
