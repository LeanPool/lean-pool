/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group7 : List Cut :=
  r0x10Chunk35 ++ r0x10Chunk36 ++ r0x10Chunk37 ++ r0x10Chunk38 ++ r0x10Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group7Mask : Nat :=
  sunMask% [
    "4000000680000000040000001404z108/8z100/a008z17/8000000001000522800148az20/402z40",
    "/10000880000080000800012z78/40000000030062b0101000010004z15/12z89/1000c00000048z",
    "66/24001400000000c01z87/4z42/280401z14/a0000020000040200800208104048z10/2008z20/",
    "10002800040000000401z40/4000000008z15/402z12/1200804004000001z23/4z22/8010010022",
    "40020020960014z13/1z17/402008000000008z14/200000012z14/8z13/1z7129/"]

theorem r0x10Group7_checked : removed layer0 (5,2,5) r0x10Group7 = r0x10Group7Mask := by
  simp only [r0x10Group7, removed_append,
    r0x10Chunk35_checked, r0x10Chunk36_checked, r0x10Chunk37_checked, r0x10Chunk38_checked,
    r0x10Chunk39_checked]
  unfold r0x10Group7Mask
  decide +kernel

end Sun273568.Prune29
