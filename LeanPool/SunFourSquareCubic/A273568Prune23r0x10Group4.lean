/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x10Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group4 : List Cut :=
  r0x10Chunk20 ++ r0x10Chunk21 ++ r0x10Chunk22 ++ r0x10Chunk23 ++ r0x10Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group4Mask : Nat :=
  sunMask% [
    "1084z10/2z21/8z10/608400208100000000800004a00000200000000201z52/104002z107/21508",
    "z18/a8z14/840002z46/484000010800000004z38/4030001808400080000000008z44/108080000",
    "00000888z14/8z11/8c000030000381000000021220008z17/10000000008z12/80980002600300e",
    "400000000880032z13/60000000020000110002z27/31a00408000ez13/5001003004z18/1000007",
    "417z2883/"]

theorem r0x10Group4_checked : removed layer0 (5,2,5) r0x10Group4 = r0x10Group4Mask := by
  simp only [r0x10Group4, removed_append,
    r0x10Chunk20_checked, r0x10Chunk21_checked, r0x10Chunk22_checked, r0x10Chunk23_checked,
    r0x10Chunk24_checked]
  unfold r0x10Group4Mask
  decide +kernel

end Sun273568.Prune23
