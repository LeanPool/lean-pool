/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x9Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group6 : List Cut :=
  r0x9Chunk30 ++ r0x9Chunk31 ++ r0x9Chunk32

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group6Mask : Nat :=
  sunMask% [
    "808z10/180018z11/82z19/4z16/8z69/8000000004z139/2z126/9900000000cz26/40000001z18",
    "/4c028z18/300a0000000002z32/400000180001z10/80008z16/4008z26/104000000002z58/8z2",
    "0/2z28/34z157/cz30/80000001z23/4z10/1000040000004008z48/8000000004z58/2061z54/2z",
    "30/1z4999/"]

theorem r0x9Group6_checked : removed layer0 (4,1,2) r0x9Group6 = r0x9Group6Mask := by
  simp only [r0x9Group6, removed_append,
    r0x9Chunk30_checked, r0x9Chunk31_checked, r0x9Chunk32_checked]
  unfold r0x9Group6Mask
  decide +kernel

end Sun273568.Prune23
