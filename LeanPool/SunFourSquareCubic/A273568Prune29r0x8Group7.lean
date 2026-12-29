/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group7 : List Cut :=
  r0x8Chunk35 ++ r0x8Chunk36 ++ r0x8Chunk37 ++ r0x8Chunk38 ++ r0x8Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group7Mask : Nat :=
  sunMask% [
    "1000004020000000001z36/dz21/c005604220422z19/2200000828z13/2z55/1z46/1z67/412880",
    "1000008800000005a008050c2008z12/1z38/20830000000523z16/4z14/8z20/40000c081001028",
    "c00420000400c10000e0868000101c008z10/c200310210410004z16/3z11/a00c40020024004008",
    "8z14/18300001620000000028z7232/"]

theorem r0x8Group7_checked : removed layer0 (4,0,4) r0x8Group7 = r0x8Group7Mask := by
  simp only [r0x8Group7, removed_append,
    r0x8Chunk35_checked, r0x8Chunk36_checked, r0x8Chunk37_checked, r0x8Chunk38_checked,
    r0x8Chunk39_checked]
  unfold r0x8Group7Mask
  decide +kernel

end Sun273568.Prune29
