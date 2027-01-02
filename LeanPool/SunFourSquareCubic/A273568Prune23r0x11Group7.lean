/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch7
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group7 : List Cut :=
  r0x11Chunk35 ++ r0x11Chunk36

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group7Mask : Nat :=
  sunMask% [
    "1188z11/20200004z13/10088000048z13/4z15/80908z54/4z11/1000000000840410fz10/10084",
    "000az10/240104000007bz6004/"]

theorem r0x11Group7_checked : removed layer0 (5,3,3) r0x11Group7 = r0x11Group7Mask := by
  simp only [r0x11Group7, removed_append,
    r0x11Chunk35_checked, r0x11Chunk36_checked]
  unfold r0x11Group7Mask
  decide +kernel

end Sun273568.Prune23
