/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x9Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group5 : List Cut :=
  r0x9Chunk25 ++ r0x9Chunk26 ++ r0x9Chunk27 ++ r0x9Chunk28 ++ r0x9Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group5Mask : Nat :=
  sunMask% [
    "600001080400000081z50/2z26/1z32/1404z11/8000000804z33/2z16/480002z41/1002z44/4z1",
    "0/15z11/1084z10/21z15/100204z41/440100000000020001004z15/8z35/80008z50/4z31/4000",
    "002z10/1z10/1z12/8000000505400000a00001z11/221z27/2z52/1003000000002200c7c680202",
    "z16/8204c8040083400241z31/10000028z12/2z10/508040200000000048018c293c070000180cz",
    "2994/"]

theorem r0x9Group5_checked : removed layer0 (4,1,2) r0x9Group5 = r0x9Group5Mask := by
  simp only [r0x9Group5, removed_append,
    r0x9Chunk25_checked, r0x9Chunk26_checked, r0x9Chunk27_checked, r0x9Chunk28_checked,
    r0x9Chunk29_checked]
  unfold r0x9Group5Mask
  decide +kernel

end Sun273568.Prune19
