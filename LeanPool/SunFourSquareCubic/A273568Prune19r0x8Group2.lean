/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x8Batch2
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group2 : List Cut :=
  r0x8Chunk10 ++ r0x8Chunk11 ++ r0x8Chunk12 ++ r0x8Chunk13 ++ r0x8Chunk14

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group2Mask : Nat :=
  sunMask% [
    "8000c80000008z43/44000810000000001z18/c000001z34/10200004z90/8z13/80200808000000",
    "06c0000000058000000040002c1081z12/484810000106200022a80804d1600000020041z22/1940",
    "80000010050800004801z27/202000005000000050022z22/8z15/501z42/100000002z57/200002",
    "88z12/260000040000000002000001a10000000a000000284021008990c0414001200208z1477/"]

theorem r0x8Group2_checked : removed layer0 (4,0,4) r0x8Group2 = r0x8Group2Mask := by
  simp only [r0x8Group2, removed_append,
    r0x8Chunk10_checked, r0x8Chunk11_checked, r0x8Chunk12_checked, r0x8Chunk13_checked,
    r0x8Chunk14_checked]
  unfold r0x8Group2Mask
  decide +kernel

end Sun273568.Prune19
