/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x6Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group6 : List Cut :=
  r0x6Chunk30 ++ r0x6Chunk31 ++ r0x6Chunk32 ++ r0x6Chunk33 ++ r0x6Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group6Mask : Nat :=
  sunMask% [
    "az12/1z29/80a00040000000068044210830840000600801200008120080024z15/20102200b044z",
    "29/180200004110008z13/4z13/300000800004z11/1a0400002000204z52/803z20/410008282z5",
    "5/1z20/8z19/40801010006z14/200080000028z22/1200000001z12/20200021000008z18/az17/",
    "8z54/10100009000000001z21/18222z29/2000110002z12/40000000188z10/82z24/1z42/84z17",
    "/3014z12/25z6110/"]

theorem r0x6Group6_checked : removed layer0 (3,0,1) r0x6Group6 = r0x6Group6Mask := by
  simp only [r0x6Group6, removed_append,
    r0x6Chunk30_checked, r0x6Chunk31_checked, r0x6Chunk32_checked, r0x6Chunk33_checked,
    r0x6Chunk34_checked]
  unfold r0x6Group6Mask
  decide +kernel

end Sun273568.Prune29
