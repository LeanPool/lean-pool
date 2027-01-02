/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x8Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group5 : List Cut :=
  r0x8Chunk25 ++ r0x8Chunk26 ++ r0x8Chunk27 ++ r0x8Chunk28 ++ r0x8Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group5Mask : Nat :=
  sunMask% [
    "80400004008000201000002z14/200000000290000001800000108z24/100000102cz16/bz11/803",
    "0208008000002800000010000000004z19/280002000400140102000002800000001200060000181",
    "100a000080000000210002z32/2800000804000000001z10/2z27/102100000018z21/8000000000",
    "14080c0888010044z37/20080008402000000004z13/86z16/8z12/4z16/20300008000000040000",
    "04800408400000e3001aa04c605z15/80004z3258/"]

theorem r0x8Group5_checked : removed layer0 (4,0,4) r0x8Group5 = r0x8Group5Mask := by
  simp only [r0x8Group5, removed_append,
    r0x8Chunk25_checked, r0x8Chunk26_checked, r0x8Chunk27_checked, r0x8Chunk28_checked,
    r0x8Chunk29_checked]
  unfold r0x8Group5Mask
  decide +kernel

end Sun273568.Prune19
