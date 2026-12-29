/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x3Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group5 : List Cut :=
  r0x3Chunk25 ++ r0x3Chunk26 ++ r0x3Chunk27 ++ r0x3Chunk28 ++ r0x3Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group5Mask : Nat :=
  sunMask% [
    "5805800000000c150000007000006z10/a0a480400000az10/5z19/100020020000014068z15/801",
    "000002000240000000aa00060001800000000074z15/1a0a0410002z10/2002200a0114000000202",
    "000000080000008z16/1404z10/101000008z10/2000001c04000004z12/1008002z12/a00003020",
    "10000024z14/2z16/4z25/202002z3864/"]

theorem r0x3Group5_checked : removed layer0 (1,2,4) r0x3Group5 = r0x3Group5Mask := by
  simp only [r0x3Group5, removed_append,
    r0x3Chunk25_checked, r0x3Chunk26_checked, r0x3Chunk27_checked, r0x3Chunk28_checked,
    r0x3Chunk29_checked]
  unfold r0x3Group5Mask
  decide +kernel

end Sun273568.Prune19
