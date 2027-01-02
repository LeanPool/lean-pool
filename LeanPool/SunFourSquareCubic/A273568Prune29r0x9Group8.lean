/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch8
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group8 : List Cut :=
  r0x9Chunk40 ++ r0x9Chunk41 ++ r0x9Chunk42 ++ r0x9Chunk43 ++ r0x9Chunk44

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group8Mask : Nat :=
  sunMask% [
    "f8041d088z12/3c22408004004408z10/80001008z15/24z48/1z32/10000002001z13/2z99/2820",
    "002z30/1040000000002z63/1z77/1z26/208002z15/1z25/1080021z20/1004002z27/801944210",
    "00420c00b0c00211z17/10012100000042z15/880120914400000030c00860c00004z89/28z28/40",
    "00804200801080200108z41/1000000004400200004z34/81z33/108z7557/"]

theorem r0x9Group8_checked : removed layer0 (4,1,2) r0x9Group8 = r0x9Group8Mask := by
  simp only [r0x9Group8, removed_append,
    r0x9Chunk40_checked, r0x9Chunk41_checked, r0x9Chunk42_checked, r0x9Chunk43_checked,
    r0x9Chunk44_checked]
  unfold r0x9Group8Mask
  decide +kernel

end Sun273568.Prune29
