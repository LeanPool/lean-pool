/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group8 : List Cut :=
  r0x7Chunk40 ++ r0x7Chunk41 ++ r0x7Chunk42 ++ r0x7Chunk43 ++ r0x7Chunk44

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group8Mask : Nat :=
  sunMask% [
    "8z11/54z16/102104214e8z15/8004210a0020020400006000003000000001000009c00000002010",
    "2000000010000100000006900500064z14/40000000801808000021107c8d8000000200400000000",
    "284z14/4081800240d0100160000029800200401z23/1014bz48/1048000000021200000000a5a58",
    "02c00c8z17/110000000002z7039/"]

theorem r0x7Group8_checked : removed layer0 (3,3,5) r0x7Group8 = r0x7Group8Mask := by
  simp only [r0x7Group8, removed_append,
    r0x7Chunk40_checked, r0x7Chunk41_checked, r0x7Chunk42_checked, r0x7Chunk43_checked,
    r0x7Chunk44_checked]
  unfold r0x7Group8Mask
  decide +kernel

end Sun273568.Prune29
