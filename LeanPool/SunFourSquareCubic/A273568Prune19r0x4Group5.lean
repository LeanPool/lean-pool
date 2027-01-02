/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x4Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x4Group5 : List Cut :=
  r0x4Chunk25 ++ r0x4Chunk26 ++ r0x4Chunk27 ++ r0x4Chunk28 ++ r0x4Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x4Group5Mask : Nat :=
  sunMask% [
    "44z48/1z23/1449000066401043200000048018z14/4z29/1z11/602000000001540400006120005",
    "0100000e6600000112z53/20040000100200002a18000504000820001z40/28z12/2z14/10200004",
    "81z11/4z33/2008z31/140a0004z30/2108a44200001000000420000001000000000101000000004",
    "806e00001000400001008002z13/4000004114000000000800043080000104001000000008z3621/"]

theorem r0x4Group5_checked : removed layer0 (2,1,4) r0x4Group5 = r0x4Group5Mask := by
  simp only [r0x4Group5, removed_append,
    r0x4Chunk25_checked, r0x4Chunk26_checked, r0x4Chunk27_checked, r0x4Chunk28_checked,
    r0x4Chunk29_checked]
  unfold r0x4Group5Mask
  decide +kernel

end Sun273568.Prune19
