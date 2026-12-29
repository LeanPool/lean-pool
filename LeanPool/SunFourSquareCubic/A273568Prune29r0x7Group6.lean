/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x7Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x7Group6 : List Cut :=
  r0x7Chunk30 ++ r0x7Chunk31 ++ r0x7Chunk32 ++ r0x7Chunk33 ++ r0x7Chunk34

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x7Group6Mask : Nat :=
  sunMask% [
    "120000120811140800000000a6400000000081000c800002z18/4z18/209z36/309000008c806400",
    "0000000901z42/8822a080054z17/30100d0006z10/1400208000000000a0004z40/821460000000",
    "0081z25/152z15/b00012000c008z124/88z60/1080000080002z16/1z38/8032008024400011z11",
    "/195080000020000az11/40801000002z17/2801dz5643/"]

theorem r0x7Group6_checked : removed layer0 (3,3,5) r0x7Group6 = r0x7Group6Mask := by
  simp only [r0x7Group6, removed_append,
    r0x7Chunk30_checked, r0x7Chunk31_checked, r0x7Chunk32_checked, r0x7Chunk33_checked,
    r0x7Chunk34_checked]
  unfold r0x7Group6Mask
  decide +kernel

end Sun273568.Prune29
