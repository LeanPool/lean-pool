/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch9
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group9 : List Cut :=
  r0x4Chunk45 ++ r0x4Chunk46 ++ r0x4Chunk47 ++ r0x4Chunk48 ++ r0x4Chunk49

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group9Mask : Nat :=
  sunMask% [
    "1002101z17/d840021800c600000000010202z12/802z45/400824801849z24/804048z13/109202",
    "40000000024z36/8z42/24z17/4804z25/2z19/91z15/30000000040150224400000000020004002",
    "z13/az36/51540000140000000084440000000040000000519000000000111028002000000008008",
    "z45/8z43/1100000000220000000008z31/1000048900001401z27/12z10/10800000001006a481z",
    "7842/"]

theorem r0x4Group9_checked : removed layer0 (2,1,4) r0x4Group9 = r0x4Group9Mask := by
  simp only [r0x4Group9, removed_append,
    r0x4Chunk45_checked, r0x4Chunk46_checked, r0x4Chunk47_checked, r0x4Chunk48_checked,
    r0x4Chunk49_checked]
  unfold r0x4Group9Mask
  decide +kernel

end Sun273568.Prune29
