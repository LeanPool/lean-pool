/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Pruner0x10Batch3
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune17

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x10Group3 : List Cut :=
  r0x10Chunk15 ++ r0x10Chunk16 ++ r0x10Chunk17

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x10Group3Mask : Nat :=
  sunMask% [
    "10000014000000000960008008z44/100000000088z11/21000000044z24/1z74/2z20/102020005",
    "00bdc4804300021z60/40000000008000000001z32/4z136/18z77/48z77/4z58/4z15/8z36/1080",
    "00006z18/741a00008001358z2624/"]

theorem r0x10Group3_checked : removed layer0 (5,2,5) r0x10Group3 = r0x10Group3Mask := by
  simp only [r0x10Group3, removed_append,
    r0x10Chunk15_checked, r0x10Chunk16_checked, r0x10Chunk17_checked]
  unfold r0x10Group3Mask
  decide +kernel

end Sun273568.Prune17
