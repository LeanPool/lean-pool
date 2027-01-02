/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group3 : List Cut :=
  r0x8Chunk15 ++ r0x8Chunk16 ++ r0x8Chunk17 ++ r0x8Chunk18 ++ r0x8Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group3Mask : Nat :=
  sunMask% [
    "10140000001z20/1b114040002z14/6c671001004z10/2000040000000002z12/808990400000000",
    "01z16/2z25/8z62/2z13/20084z29/46z22/4z19/440040000002z13/6402z40/4084z12/8000021",
    "z17/8004020c4z75/1z162/2100030000004z42/4z42/8008000000006000608z21/181000010000",
    "08z34/4000000004a020000004a00100000000040028z52/140002z21/1200000000800002z10/10",
    "400108111z27/4z25/2000002004z12/440000001000040000000008z3143/"]

theorem r0x8Group3_checked : removed layer0 (4,0,4) r0x8Group3 = r0x8Group3Mask := by
  simp only [r0x8Group3, removed_append,
    r0x8Chunk15_checked, r0x8Chunk16_checked, r0x8Chunk17_checked, r0x8Chunk18_checked,
    r0x8Chunk19_checked]
  unfold r0x8Group3Mask
  decide +kernel

end Sun273568.Prune29
