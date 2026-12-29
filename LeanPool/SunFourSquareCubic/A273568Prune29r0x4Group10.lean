/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch10
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group10 : List Cut :=
  r0x4Chunk50 ++ r0x4Chunk51 ++ r0x4Chunk52 ++ r0x4Chunk53 ++ r0x4Chunk54

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group10Mask : Nat :=
  sunMask% [
    "202084c00000000410580000000001z21/4000001098z18/4800400000006054z18/8z24/8800000",
    "00c41z23/2208082z10/880014002z16/4z12/2080000c8z17/2088000c900000001208z12/10001",
    "00400120000428z50/14z57/4z78/80az21/14000000028040000000002z35/440800214z17/5z27",
    "/2z53/1z67/1z43/2z14/2z12/4z20/8z10/8z16/20009z14/2802z34/1200a00000010008000000",
    "2z11/101000004z13/10a86000701z8560/"]

theorem r0x4Group10_checked : removed layer0 (2,1,4) r0x4Group10 = r0x4Group10Mask := by
  simp only [r0x4Group10, removed_append,
    r0x4Chunk50_checked, r0x4Chunk51_checked, r0x4Chunk52_checked, r0x4Chunk53_checked,
    r0x4Chunk54_checked]
  unfold r0x4Group10Mask
  decide +kernel

end Sun273568.Prune29
