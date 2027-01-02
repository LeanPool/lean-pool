/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x9Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group3 : List Cut :=
  r0x9Chunk15 ++ r0x9Chunk16 ++ r0x9Chunk17 ++ r0x9Chunk18 ++ r0x9Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group3Mask : Nat :=
  sunMask% [
    "648648490800b02060046z31/2400000000050204z13/800002z22/2018000004000480b2000000c",
    "00006002000020000004650401200000000010110001100080000082240000000085001c98z10/28",
    "10203084z28/4000400b2z20/800000060040000000808008280000040414000000014000001000c",
    "c20000020000004c2710d01z3110/"]

theorem r0x9Group3_checked : removed layer0 (4,1,2) r0x9Group3 = r0x9Group3Mask := by
  simp only [r0x9Group3, removed_append,
    r0x9Chunk15_checked, r0x9Chunk16_checked, r0x9Chunk17_checked, r0x9Chunk18_checked,
    r0x9Chunk19_checked]
  unfold r0x9Group3Mask
  decide +kernel

end Sun273568.Prune23
