/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x8Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group1 : List Cut :=
  r0x8Chunk5 ++ r0x8Chunk6 ++ r0x8Chunk7 ++ r0x8Chunk8 ++ r0x8Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group1Mask : Nat :=
  sunMask% [
    "8a081e005003c13c0781e0000061000008902000004044800000608z10/2z10/40000000308z16/2",
    "z28/8800000002000000004z18/4001z80/4z39/1z38/80008z23/200004z22/1z134/41z12/8z35",
    "/5040000000041400042008000000004z37/4z14/1z42/22z10/8z15/1z66/48z39/801021000088",
    "00a1z10/86000000001z22/80000008z43/204000009202z23/1z137/4000004000002z16/a20000",
    "00001880080500002z18/1000004z12/14z1119/"]

theorem r0x8Group1_checked : removed layer0 (4,0,4) r0x8Group1 = r0x8Group1Mask := by
  simp only [r0x8Group1, removed_append,
    r0x8Chunk5_checked, r0x8Chunk6_checked, r0x8Chunk7_checked, r0x8Chunk8_checked,
    r0x8Chunk9_checked]
  unfold r0x8Group1Mask
  decide +kernel

end Sun273568.Prune17
