/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x3Batch9
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x3Group9 : List Cut :=
  r0x3Chunk45 ++ r0x3Chunk46 ++ r0x3Chunk47

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x3Group9Mask : Nat :=
  sunMask% [
    "840208z16/10082z18/441008z11/1000000054080000400000000014z11/181020801020800208z",
    "28/41z15/1200000018000008z78/1z14/82z16/4z16/4800000082440100a00000az31/1z18/1z9",
    "371/"]

theorem r0x3Group9_checked : removed layer0 (1,2,4) r0x3Group9 = r0x3Group9Mask := by
  simp only [r0x3Group9, removed_append,
    r0x3Chunk45_checked, r0x3Chunk46_checked, r0x3Chunk47_checked]
  unfold r0x3Group9Mask
  decide +kernel

end Sun273568.Prune29
