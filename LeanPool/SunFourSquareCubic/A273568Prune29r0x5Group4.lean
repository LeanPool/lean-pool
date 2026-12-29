/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group4 : List Cut :=
  r0x5Chunk20 ++ r0x5Chunk21 ++ r0x5Chunk22 ++ r0x5Chunk23 ++ r0x5Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group4Mask : Nat :=
  sunMask% [
    "1a0240068000000030834z15/c00644z15/910022000000000400000014040000000021802148000",
    "00042200000c8z10/6001z13/9021080814802z27/4z22/810000202a6828009a0a000000000cz16",
    "/40000010000000002z44/100200000004008a0000023z10/19z36/20020000201160200010800d8",
    "4020024z11/68600080018z17/30006z3112/"]

theorem r0x5Group4_checked : removed layer0 (2,5,5) r0x5Group4 = r0x5Group4Mask := by
  simp only [r0x5Group4, removed_append,
    r0x5Chunk20_checked, r0x5Chunk21_checked, r0x5Chunk22_checked, r0x5Chunk23_checked,
    r0x5Chunk24_checked]
  unfold r0x5Group4Mask
  decide +kernel

end Sun273568.Prune29
