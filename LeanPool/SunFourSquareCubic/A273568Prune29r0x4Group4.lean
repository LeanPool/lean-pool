/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch4
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group4 : List Cut :=
  r0x4Chunk20 ++ r0x4Chunk21 ++ r0x4Chunk22 ++ r0x4Chunk23 ++ r0x4Chunk24

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group4Mask : Nat :=
  sunMask% [
    "6z129/8z47/82z20/24z28/2400000024z69/4z18/22z13/60004z135/1000000000140049840400",
    "00000010808101z13/41z30/21z21/102z23/2000804z13/5z12/2000000004z19/2100c000ccf84",
    "z22/172f106z10/40010002000000000400000008z24/4z27/2z18/4000000004z19/880000002z1",
    "9/101z39/8000414086z13/30040008z18/38z37/1340000000001z52/680000280201000c040020",
    "0000001800004z23/4808z3214/"]

theorem r0x4Group4_checked : removed layer0 (2,1,4) r0x4Group4 = r0x4Group4Mask := by
  simp only [r0x4Group4, removed_append,
    r0x4Chunk20_checked, r0x4Chunk21_checked, r0x4Chunk22_checked, r0x4Chunk23_checked,
    r0x4Chunk24_checked]
  unfold r0x4Group4Mask
  decide +kernel

end Sun273568.Prune29
