/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x9Batch0
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group0 : List Cut :=
  r0x9Chunk0 ++ r0x9Chunk1 ++ r0x9Chunk2 ++ r0x9Chunk3 ++ r0x9Chunk4

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group0Mask : Nat :=
  sunMask% [
    "302080100800402z20/4z14/808z26/1z128/2z24/2z53/a8z26/2z12/10002z18/8100010000002",
    "80000000080000020008z17/2z12/800006a00000000015000000001z17/4000008z14/400220000",
    "000022z11/7z15/e03200000000021080a002120908410210800000680200000012008000a100200",
    "00001040022008z12/4000bz15/52z26/2z15/402080000080020000000008482080033082200000",
    "04c201000508400"]

theorem r0x9Group0_checked : removed layer0 (4,1,2) r0x9Group0 = r0x9Group0Mask := by
  simp only [r0x9Group0, removed_append,
    r0x9Chunk0_checked, r0x9Chunk1_checked, r0x9Chunk2_checked, r0x9Chunk3_checked,
    r0x9Chunk4_checked]
  unfold r0x9Group0Mask
  decide +kernel

end Sun273568.Prune23
