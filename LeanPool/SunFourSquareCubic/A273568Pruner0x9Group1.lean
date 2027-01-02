/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x9Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group1 : List Cut :=
  r0x9Chunk5 ++ r0x9Chunk6 ++ r0x9Chunk7 ++ r0x9Chunk8 ++ r0x9Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group1Mask : Nat :=
  sunMask% [
    "480034z38/4040044z12/10000000002z13/21z23/1z17/220000000044800000000200000800200",
    "6z38/42040080000180001z11/8000200108z27/9z109/204z20/1002000041z10/38z27/4100000",
    "0004z26/14c910000900024z20/1000000810005800000004z16/2z17/168z38/488000001100001",
    "80002z17/2z30/240000020000124044448000200089000002000400001z13/13z41/60000200300",
    "8z52/2z17/8z15/101800108z16/200008810000002z458/"]

theorem r0x9Group1_checked : removed layer0 (4,1,2) r0x9Group1 = r0x9Group1Mask := by
  simp only [r0x9Group1, removed_append,
    r0x9Chunk5_checked, r0x9Chunk6_checked, r0x9Chunk7_checked, r0x9Chunk8_checked,
    r0x9Chunk9_checked]
  unfold r0x9Group1Mask
  decide +kernel

end Sun273568.Prune17
