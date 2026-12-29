/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29r0x8Batch9
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune29

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x8Group9 : List Cut :=
  r0x8Chunk45 ++ r0x8Chunk46 ++ r0x8Chunk47 ++ r0x8Chunk48

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x8Group9Mask : Nat :=
  sunMask% [
    "1z29/1201404028z11/5z24/2z29/cz42/520008400012028z19/2z42/1081z24/40808004z14/8z",
    "34/20200440032z32/219z16/844z12/2z10/6000000092z35/8009z20/24z39/1z18/2000020c02",
    "820400az10/45z10/28z21/450a06z9166/"]

theorem r0x8Group9_checked : removed layer0 (4,0,4) r0x8Group9 = r0x8Group9Mask := by
  simp only [r0x8Group9, removed_append,
    r0x8Chunk45_checked, r0x8Chunk46_checked, r0x8Chunk47_checked, r0x8Chunk48_checked]
  unfold r0x8Group9Mask
  decide +kernel

end Sun273568.Prune29
