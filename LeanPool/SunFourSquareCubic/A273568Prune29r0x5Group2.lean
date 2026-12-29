/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x5Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x5Group2 : List Cut :=
  r0x5Chunk10 ++ r0x5Chunk11 ++ r0x5Chunk12 ++ r0x5Chunk13 ++ r0x5Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x5Group2Mask : Nat :=
  sunMask% [
    "102002000000104z12/1z122/810000000400008000002200000003z12/2000000004z44/4z21/80",
    "0010000005z11/c44z57/44444z20/11400800100200001000000001000000000800000000060010",
    "04z19/48z36/20c0040231002000000008801z13/10000002004008z15/2z34/440048ac14818505",
    "006z16/245z11/200cz20/200000002000114000012a0000204z10/4002000030810814z27/1az19",
    "/10288000101281z1543/"]

theorem r0x5Group2_checked : removed layer0 (2,5,5) r0x5Group2 = r0x5Group2Mask := by
  simp only [r0x5Group2, removed_append,
    r0x5Chunk10_checked, r0x5Chunk11_checked, r0x5Chunk12_checked, r0x5Chunk13_checked,
    r0x5Chunk14_checked]
  unfold r0x5Group2Mask
  decide +kernel

end Sun273568.Prune29
