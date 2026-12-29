/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group4 : List Cut :=
  r0x10Chunk20 ++ r0x10Chunk21 ++ r0x10Chunk22 ++ r0x10Chunk23 ++ r0x10Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group4Mask : Nat :=
  sunMask% [
    "12z17/10000800000020000020000122z11/50200000020000000008z16/2z33/4z19/4z20/a0804",
    "040000008z34/252200000000022z13/21z14/24000000800000308z13/400243000006z15/4z25/",
    "12408802z10/b00800002010000022a00220020000084z145/120000008z11/4004z12/22z26/200",
    "000001z20/2z17/5033402064800000000c8z28/9a00d00000002804z40/144z20/1z17/3008z11/",
    "402012z38/1z12/80008z10/4z45/60001z3815/"]

theorem r0x10Group4_checked : removed layer0 (5,2,5) r0x10Group4 = r0x10Group4Mask := by
  simp only [r0x10Group4, removed_append,
    r0x10Chunk20_checked, r0x10Chunk21_checked, r0x10Chunk22_checked, r0x10Chunk23_checked,
    r0x10Chunk24_checked]
  unfold r0x10Group4Mask
  decide +kernel

end Sun273568.Prune29
