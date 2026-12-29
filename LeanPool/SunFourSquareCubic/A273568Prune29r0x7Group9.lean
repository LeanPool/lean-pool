/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch9
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group9 : List Cut :=
  r0x7Chunk45 ++ r0x7Chunk46 ++ r0x7Chunk47 ++ r0x7Chunk48 ++ r0x7Chunk49

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group9Mask : Nat :=
  sunMask% [
    "2z18/28z13/14z19/210010920060001800000000040040002000800020000000004z10/20200000",
    "006000001z12/800402z19/1089090040240008000000000300001000008200002z11/1008z16/64",
    "00000008z16/8z22/8z54/2000008z106/2z22/10000000001000048000000001z15/1200000004z",
    "15/124z12/cz30/4z16/4004z14/41001000008z18/4004z24/8z36/100120000008000010208421",
    "02z22/10a1z18/81008200000800020004040001080805z15/60402a000005z19/805008004z7442",
    "/"]

theorem r0x7Group9_checked : removed layer0 (3,3,5) r0x7Group9 = r0x7Group9Mask := by
  simp only [r0x7Group9, removed_append,
    r0x7Chunk45_checked, r0x7Chunk46_checked, r0x7Chunk47_checked, r0x7Chunk48_checked,
    r0x7Chunk49_checked]
  unfold r0x7Group9Mask
  decide +kernel

end Sun273568.Prune29
