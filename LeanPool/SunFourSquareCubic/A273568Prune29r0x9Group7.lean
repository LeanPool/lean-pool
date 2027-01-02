/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group7 : List Cut :=
  r0x9Chunk35 ++ r0x9Chunk36 ++ r0x9Chunk37 ++ r0x9Chunk38 ++ r0x9Chunk39

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group7Mask : Nat :=
  sunMask% [
    "2004z15/1z11/9004z15/10100000014z50/2z18/42001400002z10/800000180001z44/80401004",
    "z35/2z16/1805z22/1201z20/805z13/20000022100408z11/80000000202z12/8008z11/1402000",
    "142z29/1z13/21000001001080000120200000002z33/12048z40/82z28/4z18/2104z10/2ef1806",
    "02080080200000000082003820000000800011800000000204006002004z15/400000002z21/11z1",
    "6/88z53/1z11/1800000900000122404z6717/"]

theorem r0x9Group7_checked : removed layer0 (4,1,2) r0x9Group7 = r0x9Group7Mask := by
  simp only [r0x9Group7, removed_append,
    r0x9Chunk35_checked, r0x9Chunk36_checked, r0x9Chunk37_checked, r0x9Chunk38_checked,
    r0x9Chunk39_checked]
  unfold r0x9Group7Mask
  decide +kernel

end Sun273568.Prune29
