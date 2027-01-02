/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19r0x9Batch6
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune19

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x9Group6 : List Cut :=
  r0x9Chunk30 ++ r0x9Chunk31

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x9Group6Mask : Nat :=
  sunMask% [
    "2z14/9080000008z23/30000000088001z49/18z16/2850801z78/c0881004z76/20002z17/a0000",
    "8z16/4z45/a0504z3878/"]

theorem r0x9Group6_checked : removed layer0 (4,1,2) r0x9Group6 = r0x9Group6Mask := by
  simp only [r0x9Group6, removed_append,
    r0x9Chunk30_checked, r0x9Chunk31_checked]
  unfold r0x9Group6Mask
  decide +kernel

end Sun273568.Prune19
