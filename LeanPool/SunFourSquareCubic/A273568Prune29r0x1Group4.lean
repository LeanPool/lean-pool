/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group4 : List Cut :=
  r0x1Chunk20 ++ r0x1Chunk21 ++ r0x1Chunk22 ++ r0x1Chunk23 ++ r0x1Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group4Mask : Nat :=
  sunMask% [
    "28z10/55d00002a801e400028000100800084z37/840040000001084001z10/8z12/a06000054408",
    "2000001z16/40508z15/41402z17/90052280250a00012z14/2018000000810800003000000001z3",
    "0/80011000201000002z17/44a01002z21/21042000000000808z17/48z34/800800100001z42/4z",
    "13/101400801052z12/81005803z23/d60001z5913/"]

theorem r0x1Group4_checked : removed layer0 (0,4,4) r0x1Group4 = r0x1Group4Mask := by
  simp only [r0x1Group4, removed_append,
    r0x1Chunk20_checked, r0x1Chunk21_checked, r0x1Chunk22_checked, r0x1Chunk23_checked,
    r0x1Chunk24_checked]
  unfold r0x1Group4Mask
  decide +kernel

end Sun273568.Prune29
