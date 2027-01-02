/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x1Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x1Group5 : List Cut :=
  r0x1Chunk25 ++ r0x1Chunk26 ++ r0x1Chunk27 ++ r0x1Chunk28 ++ r0x1Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x1Group5Mask : Nat :=
  sunMask% [
    "8z19/1z26/4z124/4z10/1z80/400004z16/2z58/2080104z18/82z31/104z37/1008z16/1001z27",
    "/c03z13/8060000cz13/4z16/1z70/210080000000480000240200002010000000010000004z78/4",
    "0080804z15/2z32/80200020001800800400az22/600408010000az20/2000000001z26/22000404",
    "4281z16/100000010a040000000040000020100000cz10/900000004z19/1080104020041z27/82z",
    "13/4z15/2z18/2z127/4010a800018a000042800000000400a004a8z12/48z6461/"]

theorem r0x1Group5_checked : removed layer0 (0,4,4) r0x1Group5 = r0x1Group5Mask := by
  simp only [r0x1Group5, removed_append,
    r0x1Chunk25_checked, r0x1Chunk26_checked, r0x1Chunk27_checked, r0x1Chunk28_checked,
    r0x1Chunk29_checked]
  unfold r0x1Group5Mask
  decide +kernel

end Sun273568.Prune29
