/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group6 : List Cut :=
  r0x10Chunk30 ++ r0x10Chunk31 ++ r0x10Chunk32 ++ r0x10Chunk33 ++ r0x10Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group6Mask : Nat :=
  sunMask% [
    "1000000000408z34/c0020000000010060402z49/20402z30/8z45/601z20/8040010dz12/24z16/",
    "1z61/8z12/4z11/8z44/9cz16/200000102708z11/4z10/8z23/2002c00000001c03008808000000",
    "0002z154/5z46/4z124/18cz73/460018z10/2z74/1009000000012z26/2z12/5z38/8z39/az26/1",
    "052080000000046z34/30000000080000000004z11/24100002080000002z11/4000040000000180",
    "0208240086z18/900248c0124z12/8z5803/"]

theorem r0x10Group6_checked : removed layer0 (5,2,5) r0x10Group6 = r0x10Group6Mask := by
  simp only [r0x10Group6, removed_append,
    r0x10Chunk30_checked, r0x10Chunk31_checked, r0x10Chunk32_checked, r0x10Chunk33_checked,
    r0x10Chunk34_checked]
  unfold r0x10Group6Mask
  decide +kernel

end Sun273568.Prune29
