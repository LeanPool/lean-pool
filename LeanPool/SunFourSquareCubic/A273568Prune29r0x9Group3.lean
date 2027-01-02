/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group3 : List Cut :=
  r0x9Chunk15 ++ r0x9Chunk16 ++ r0x9Chunk17 ++ r0x9Chunk18 ++ r0x9Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group3Mask : Nat :=
  sunMask% [
    "2z128/8040cz27/4204z18/8z20/1z17/200000004215006z21/a4401z23/8100000000a80300000",
    "00028000000004000008z14/220001z12/44808011z13/11000az15/4z40/12z13/1201z33/20020",
    "2001z28/8z34/40032az35/1z47/4202z18/4004z24/111504000000080000220800000000040000",
    "28200000c100504080000002z18/4020808z19/40822200000004011z29/444z15/220000008z42/",
    "2z76/400002z123/2008000000004z20/1801001z3194/"]

theorem r0x9Group3_checked : removed layer0 (4,1,2) r0x9Group3 = r0x9Group3Mask := by
  simp only [r0x9Group3, removed_append,
    r0x9Chunk15_checked, r0x9Chunk16_checked, r0x9Chunk17_checked, r0x9Chunk18_checked,
    r0x9Chunk19_checked]
  unfold r0x9Group3Mask
  decide +kernel

end Sun273568.Prune29
