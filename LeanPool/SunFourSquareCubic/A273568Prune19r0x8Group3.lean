/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x8Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group3 : List Cut :=
  r0x8Chunk15 ++ r0x8Chunk16 ++ r0x8Chunk17 ++ r0x8Chunk18 ++ r0x8Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group3Mask : Nat :=
  sunMask% [
    "14000008c000000004000000324360000cz14/1z17/201004z42/4400008z10/414ce40152008200",
    "80400000002000141000c000040025010c1z14/1042z15/200000008000284z17/a06d0010000001",
    "a00080000222z14/4z34/14z33/c0001a00020004z12/c3z20/20704000cz12/8z13/2011100028z",
    "12/2z87/800002z39/4z57/1042z16/82080000040000000407z2145/"]

theorem r0x8Group3_checked : removed layer0 (4,0,4) r0x8Group3 = r0x8Group3Mask := by
  simp only [r0x8Group3, removed_append,
    r0x8Chunk15_checked, r0x8Chunk16_checked, r0x8Chunk17_checked, r0x8Chunk18_checked,
    r0x8Chunk19_checked]
  unfold r0x8Group3Mask
  decide +kernel

end Sun273568.Prune19
