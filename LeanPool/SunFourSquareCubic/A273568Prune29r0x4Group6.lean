/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x4Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group6 : List Cut :=
  r0x4Chunk30 ++ r0x4Chunk31 ++ r0x4Chunk32 ++ r0x4Chunk33 ++ r0x4Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group6Mask : Nat :=
  sunMask% [
    "181223000088400244400000008z26/884z10/8cz11/3000000004z29/8022z33/4000000022z30/",
    "1000000000820600002c4z20/140808z16/2z12/3800002110002000000000104400az142/180002",
    "0000000400010800021z27/1080000021z23/2z58/20001000cz35/840800000002028z18/1z17/1",
    "08z22/14z26/4z14/4z46/88z38/10000002z21/88z12/808002z17/100148z11/20000002000000",
    "00018z18/400040000010000101c15018z30/184az5280/"]

theorem r0x4Group6_checked : removed layer0 (2,1,4) r0x4Group6 = r0x4Group6Mask := by
  simp only [r0x4Group6, removed_append,
    r0x4Chunk30_checked, r0x4Chunk31_checked, r0x4Chunk32_checked, r0x4Chunk33_checked,
    r0x4Chunk34_checked]
  unfold r0x4Group6Mask
  decide +kernel

end Sun273568.Prune29
