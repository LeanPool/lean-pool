/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x3Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group3 : List Cut :=
  r0x3Chunk15 ++ r0x3Chunk16 ++ r0x3Chunk17 ++ r0x3Chunk18 ++ r0x3Chunk19

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group3Mask : Nat :=
  sunMask% [
    "48z11/4000020000000001z29/2001z16/4504008z15/400000000400280002z15/8001800000000",
    "0400000016z46/400000044804004102608z18/48z14/81z13/210000000006z18/c030000018210",
    "0000008000004z17/144z16/80800008z10/4z60/4008008z22/c000200000004z18/4z22/42001z",
    "15/40000802408048z28/800000002z16/40000000008z23/10002002010000001z17/8018z23/18",
    "z12/200c4080000000200000000608z26/1000201000012000000010080040040008000009400001",
    "00000000028z15/1az2516/"]

theorem r0x3Group3_checked : removed layer0 (1,2,4) r0x3Group3 = r0x3Group3Mask := by
  simp only [r0x3Group3, removed_append,
    r0x3Chunk15_checked, r0x3Chunk16_checked, r0x3Chunk17_checked, r0x3Chunk18_checked,
    r0x3Chunk19_checked]
  unfold r0x3Group3Mask
  decide +kernel

end Sun273568.Prune23
