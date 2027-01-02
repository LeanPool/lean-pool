/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group1 : List Cut :=
  r0x8Chunk5 ++ r0x8Chunk6 ++ r0x8Chunk7 ++ r0x8Chunk8 ++ r0x8Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group1Mask : Nat :=
  sunMask% [
    "1e4z45/42z21/400010649080000000001000202z322/2022z20/2200400000001002z19/8000000",
    "088z14/4000000080000000040021380008000000000200009c00000000084ez53/2700000000070",
    "024a0000502005154z11/28z52/8820000104z13/8z19/80000001010000008008z47/5004z17/10",
    "008z12/1c45z28/22z39/8820410000000001z39/4102000084z28/204z21/8z83/800442422z16/",
    "88000002200000008z1197/"]

theorem r0x8Group1_checked : removed layer0 (4,0,4) r0x8Group1 = r0x8Group1Mask := by
  simp only [r0x8Group1, removed_append,
    r0x8Chunk5_checked, r0x8Chunk6_checked, r0x8Chunk7_checked, r0x8Chunk8_checked,
    r0x8Chunk9_checked]
  unfold r0x8Group1Mask
  decide +kernel

end Sun273568.Prune29
