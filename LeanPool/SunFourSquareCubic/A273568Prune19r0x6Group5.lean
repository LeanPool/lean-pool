/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x6Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x6Group5 : List Cut :=
  r0x6Chunk25 ++ r0x6Chunk26 ++ r0x6Chunk27 ++ r0x6Chunk28 ++ r0x6Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x6Group5Mask : Nat :=
  sunMask% [
    "30004z10/90080000000048c002000000010181800c001z22/2000000002z43/200080000001z45/",
    "1z14/108000ez25/444040000100200000000402a0000000021z11/4z10/1000000021z26/1z14/1",
    "0800000421000000000109z12/100000000040000400001002z10/1z26/28z38/800004002200003",
    "05e40002014009z15/2001001000088000000008z13/2z11/1000000100002000004308z18/8001z",
    "58/4z14/101b8c008c2480b049013z3481/"]

theorem r0x6Group5_checked : removed layer0 (3,0,1) r0x6Group5 = r0x6Group5Mask := by
  simp only [r0x6Group5, removed_append,
    r0x6Chunk25_checked, r0x6Chunk26_checked, r0x6Chunk27_checked, r0x6Chunk28_checked,
    r0x6Chunk29_checked]
  unfold r0x6Group5Mask
  decide +kernel

end Sun273568.Prune19
