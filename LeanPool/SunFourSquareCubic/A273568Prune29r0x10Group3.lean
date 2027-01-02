/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x10Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group3 : List Cut :=
  r0x10Chunk15 ++ r0x10Chunk16 ++ r0x10Chunk17 ++ r0x10Chunk18 ++ r0x10Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group3Mask : Nat :=
  sunMask% [
    "81z40/1004z14/cz14/28000000000220008z47/40582z40/58z26/8z49/1z30/3z31/8z10/80144",
    "z24/4100014z21/4000000004z11/82z10/300002101z60/2400000008010002z18/42z15/4z145/",
    "8000000024z15/8z54/4000800004z33/a8a41z10/2884122201008200002a04z10/810000200001",
    "z11/214c480001010202003081002z13/2091000000004c800004022608000000024400900000000",
    "9z10/4z2832/"]

theorem r0x10Group3_checked : removed layer0 (5,2,5) r0x10Group3 = r0x10Group3Mask := by
  simp only [r0x10Group3, removed_append,
    r0x10Chunk15_checked, r0x10Chunk16_checked, r0x10Chunk17_checked, r0x10Chunk18_checked,
    r0x10Chunk19_checked]
  unfold r0x10Group3Mask
  decide +kernel

end Sun273568.Prune29
