/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x9Batch1
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group1 : List Cut :=
  r0x9Chunk5 ++ r0x9Chunk6 ++ r0x9Chunk7 ++ r0x9Chunk8 ++ r0x9Chunk9

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group1Mask : Nat :=
  sunMask% [
    "2800004z113/8802080080208z23/82z18/4200404z20/108z25/8d004z54/1a2z14/2da22288000",
    "1044800010000008z62/4z27/4z187/202z11/8z11/8z163/11000000008z30/2z14/4z30/8z39/8",
    "z25/4418000000c004z12/8z10/1284z78/8z14/1z23/400c4z10/188z51/4002z23/1z25/8001z3",
    "0/1081z88/2z15/200000908z14/2000000002z17/80401z19/20200004z17/80001804008z32/2z",
    "13/22000004z20/612200200000064z19/9z75/2z623/"]

theorem r0x9Group1_checked : removed layer0 (4,1,2) r0x9Group1 = r0x9Group1Mask := by
  simp only [r0x9Group1, removed_append,
    r0x9Chunk5_checked, r0x9Chunk6_checked, r0x9Chunk7_checked, r0x9Chunk8_checked,
    r0x9Chunk9_checked]
  unfold r0x9Group1Mask
  decide +kernel

end Sun273568.Prune29
